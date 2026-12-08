using System.Numerics;
using System.Reflection;
using System.Text;
using System.Text.RegularExpressions;
using System.Xml.Linq;
using KatLang.Semantics;

namespace KatLang.Formatting.PublicApi.Tests;

/// <summary>
/// The pre-release public API audit (#11, September 2026), pinned from a NON-friend consumer:
/// the contracts a NuGet host relies on that the exact public API baseline alone would not
/// protect — a regeneration can bless a re-exposed implementation type, and the baseline says
/// nothing about how an entry point answers a null argument, whether an overload set is
/// ambiguous, whether the package carries its documentation, or whether the C# examples of the
/// README and the .NET guide still compile.
/// </summary>
public class HostApiContractTests
{
    [Fact]
    public void SemanticModelResourceRefusal_IsADocumentedPublicExceptionAndDoesNotPublish()
    {
        var shared = new Algorithm.User(null, [], [], [], [new Expr.Num(1)]);
        var root = new Algorithm.User(null, [], [], Enumerable.Range(0, 64)
            .Select(i => new Property($"P{i}", shared)).ToArray(), [new Expr.Resolve("P0")]);
        SemanticModel? model = null;
        var error = Assert.Throws<InvalidOperationException>(() => model = SemanticModelBuilder.Build(root,
            new SourceProcessingLimits { MaxStaticStructureBytes = 1024 }));
        Assert.Contains("static-analysis resource budget", error.Message, StringComparison.Ordinal);
        Assert.NotNull(error.InnerException);
        Assert.False(error.InnerException.GetType().IsVisible);
        Assert.Null(model);
        Assert.NotNull(SemanticModelBuilder.Build(root));
    }

    [Fact]
    public void SemanticModelConfiguredAdmission_PreservesArgumentCancellationAndIdentityContracts()
    {
        var parsed = Parser.Parse("A=1\nA+0");
        Assert.False(parsed.HasErrors);
        AssertNullArgument("root", () => SemanticModelBuilder.Build(null!, SourceProcessingLimits.Default));
        AssertNullArgument("sourceProcessingLimits", () => SemanticModelBuilder.Build(parsed.Root, (SourceProcessingLimits)null!));
        var properties = new List<Property>();
        var cyclic = new Algorithm.User(null, [], [], properties, []);
        properties.Add(new Property("Self", cyclic));
        Assert.Throws<ArgumentException>(() => SemanticModelBuilder.Build(cyclic));
        Assert.Throws<ArgumentException>(() => SemanticModelBuilder.Build(cyclic, SourceProcessingLimits.Default));
        using var cts = new CancellationTokenSource();
        cts.Cancel();
        var error = Assert.Throws<OperationCanceledException>(() => SemanticModelBuilder.Build(parsed.Root,
            SourceProcessingLimits.Default, cts.Token));
        Assert.Equal(cts.Token, error.CancellationToken);
        var model = SemanticModelBuilder.Build(parsed.Root, SourceProcessingLimits.Default);
        var reference = model.FindResolutionAt(new SourcePosition(2, 1));
        Assert.NotNull(reference);
        Assert.Equal("A", reference.ResolvedDeclaration!.Name);
        Assert.Same(model.Declarations.Single(d => d.Name == "A"), reference.ResolvedDeclaration);
        Assert.Equal(SemanticModelBuilder.Build(parsed).FindResolutionAt(new SourcePosition(2, 1))!.ResolvedDeclaration,
            reference.ResolvedDeclaration);
        // A genuinely host-built Resolved graph crosses fresh admission; its declaration
        // identity must be the same object selected by the model's public reference.
        var hostProperty = new Property("A", new Algorithm.User(null, [], [], [], [new Expr.Num(1)]))
        {
            DeclarationSpans = [new SourceSpan(new SourcePosition(1, 1), new SourcePosition(1, 2))],
        };
        var hostReference = new Expr.Resolve("A")
        {
            Span = new SourceSpan(new SourcePosition(2, 1), new SourcePosition(2, 2)),
        };
        var hostRoot = new Algorithm.User(null, [], [], [hostProperty], [hostReference]);
        var hostModel = SemanticModelBuilder.Build(hostRoot, SourceProcessingLimits.Default);
        Assert.Same(hostModel.Declarations.Single(d => d.Name == "A"),
            hostModel.FindResolutionAt(new SourcePosition(2, 1))!.ResolvedDeclaration);
    }

    private static readonly Assembly KatLangAssembly = typeof(KatLangEngine).Assembly;

    // ── Implementation machinery stays internal ──────────────────────────────

    /// <summary>
    /// Implementation machinery the audit made internal or deleted, by full name. Re-exposing
    /// one is a deliberate public API decision, never a baseline refresh.
    /// </summary>
    private static readonly string[] NonPublicTypeNames =
    [
        "KatLang.CallableArityFacts",
        "KatLang.CallableBindingCapture",
        "KatLang.CallableBindingNode",
        "KatLang.CallableBindingPlan",
        "KatLang.CallableParameter",
        "KatLang.CallableParameterSource",
        "KatLang.CallableSignature",
        "KatLang.CallableSignatureDiagnostics",
        "KatLang.CaptureBindingNode",
        "KatLang.CollectingCaptureBindingNode",
        "KatLang.ListValueBindingNode",
        "KatLang.PatternListBindingPlan",
        "KatLang.SequenceValueBindingNode",
        "KatLang.UnpackingBindingNode",
        "KatLang.Semantics.SyntaxWalker",
        // Code links: the public face is CodeLink and its results; the format's coder, its
        // model and the WTF-8 conversion behind them are implementation.
        "KatLang.CodeLinkFormat",
        "KatLang.CodeLinkModel",
        "KatLang.Wtf8",
        "KatLang.Wtf8+Reader",
    ];

    [Fact]
    public void ImplementationMachinery_IsNotPublic()
    {
        var exported = KatLangAssembly.GetExportedTypes()
            .Select(static type => type.FullName)
            .ToHashSet(StringComparer.Ordinal);

        Assert.DoesNotContain(NonPublicTypeNames, exported.Contains);
    }

    [Theory]
    [InlineData(typeof(KatLangEngine), "EvaluateToString")]
    [InlineData(typeof(KatLangEngine), "EvaluateToStringAsync")]
    [InlineData(typeof(SemanticModelBuilder), "EnumerateIdentifierOccurrences")]
    [InlineData(typeof(SemanticModelBuilder), "EnumerateDeclarationOccurrences")]
    [InlineData(typeof(SemanticModelBuilder), "EnumeratePropertyInfos")]
    [InlineData(typeof(Result), "Normalize")]
    [InlineData(typeof(Result), "LanguageAtoms")]
    [InlineData(typeof(Result), "ToHostAtoms")]
    [InlineData(typeof(Result), "ValueCount")]
    [InlineData(typeof(Result), "SingleAtomicNumber")]
    [InlineData(typeof(Result), "ToItems")]
    [InlineData(typeof(Result), "SpreadItems")]
    [InlineData(typeof(Result), "ProjectionItems")]
    [InlineData(typeof(Result), "StructureItems")]
    [InlineData(typeof(Result), "Index")]
    [InlineData(typeof(Result), "AsIndex")]
    [InlineData(typeof(Result), "FromItems")]
    [InlineData(typeof(RunResult.NoProgramOutput), "DefaultMessage")]
    [InlineData(typeof(EvalError.ArityMismatch), "Signature")]
    [InlineData(typeof(EvalError.VariadicArityMismatch), "Signature")]
    public void RemovedOrInternalizedMember_IsNotPublic(Type type, string memberName)
        => Assert.Empty(type.GetMember(memberName, BindingFlags.Public | BindingFlags.Instance | BindingFlags.Static));

    [Fact]
    public void SemanticModels_ComeOnlyFromTheBuilder()
        => Assert.Empty(typeof(SemanticModel).GetConstructors());

    [Fact]
    public void ResultKeepsTheHostValueModel()
    {
        // The documented host views survive the internalization of the evaluator's views.
        Assert.Equal((Decimal128?)5, new Result.SequenceValue([new Result.Atom(5)]).AsNum());
        Assert.True(new Result.SequenceValue([new Result.Bool(true)]).AsBool());
        Assert.Equal(
            new Result.ListValue([new Result.Atom(1), new Result.Str("a")]),
            new Result.ListValue([new Result.Atom(1), new Result.Str("a")]),
            Result.ValueComparer);
    }

    [Fact]
    public void HostBuiltRedundantSingletonSequences_AreValidViewInputs()
    {
        // A host may wrap a scalar in any number of one-item sequences through the public
        // constructors; both views see through them, and only through them.
        Result number = new Result.Atom(5);
        Result truth = new Result.Bool(true);
        for (var i = 0; i < 10_000; i++)
        {
            number = new Result.SequenceValue([number]);
            truth = new Result.SequenceValue([truth]);
        }

        Assert.Equal((Decimal128?)5, number.AsNum());
        Assert.Null(number.AsBool());
        Assert.True(truth.AsBool());
        Assert.Null(truth.AsNum());
        Assert.Null(new Result.SequenceValue([number, number]).AsNum());
        Assert.Null(new Result.SequenceValue([new Result.ListValue([new Result.Atom(5)])]).AsNum());
        Assert.Null(new Result.SequenceValue([new Result.ListValue([new Result.Bool(true)])]).AsBool());
    }

    // ── Overload sets are unambiguous ─────────────────────────────────────────

    [Theory]
    [InlineData(nameof(Evaluator.Run))]
    [InlineData(nameof(Evaluator.RunAsync))]
    [InlineData(nameof(Evaluator.RunFlat))]
    [InlineData(nameof(Evaluator.RunFlatAsync))]
    public void EvaluatorEntryFamily_HasExactlyOneOverloadPerArity(string name)
    {
        var arities = typeof(Evaluator).GetMethods(BindingFlags.Public | BindingFlags.Static)
            .Where(method => method.Name == name)
            .Select(static method => method.GetParameters().Length)
            .ToList();

        Assert.NotEmpty(arities);
        Assert.Equal(arities.Count, arities.Distinct().Count());
    }

    /// <summary>
    /// A compile-time pin as much as a runtime one: these positional-<c>null</c> calls were
    /// ambiguous (CS0121) while a four-argument host-operation overload sat beside the
    /// four-argument seeded one, so reintroducing it breaks this project's build.
    /// </summary>
    [Fact]
    public async Task PositionalNullArguments_SelectExactlyOneOverload()
    {
        var expr = new Expr.Binary(BinaryOp.Add, new Expr.Num(1), new Expr.Num(2));

        Assert.Equal((Decimal128?)3, Evaluator.Run(expr, null, null, CancellationToken.None).Value.AsNum());
        Assert.Equal((Decimal128?)3, (await Evaluator.RunAsync(expr, null, null, CancellationToken.None)).Value.AsNum());
        Assert.Single(Evaluator.RunFlat(expr, null, null, CancellationToken.None).Value);
        Assert.Single((await Evaluator.RunFlatAsync(expr, null, null, CancellationToken.None)).Value);
    }

    // ── CLR arguments fail predictably ───────────────────────────────────────

    [Fact]
    public void SynchronousEntryPoints_RejectNullArguments()
    {
        var one = new Expr.Num(1);

        AssertNullArgument("source", () => KatLangEngine.Run(null!));
        AssertNullArgument("source", () => KatLangEngine.EvaluateToAtoms(null!));
        AssertNullArgument("source", () => Parser.Parse(null!));
        AssertNullArgument("source", () => Parser.Parse(null!, new RunOptions()));
        AssertNullArgument("expr", () => Evaluator.Run(null!));
        AssertNullArgument("expr", () => Evaluator.Run(null!, (EvaluationLimits?)null));
        AssertNullArgument("expr", () => Evaluator.Run(null!, null, null, CancellationToken.None));
        AssertNullArgument("expr", () => Evaluator.Run(null!, HostOperations.Create(), null, null, CancellationToken.None));
        AssertNullArgument("hostOperations", () => Evaluator.Run(one, (HostOperations)null!, null, null, CancellationToken.None));
        AssertNullArgument("expr", () => Evaluator.RunFlat(null!));
        AssertNullArgument("diag", () => KatLangError.FromDiagnostic(null!));
        AssertNullArgument("error", () => KatLangError.FromEvalError(null!));
        AssertNullArgument("errors", () => new KatLangException(null!));
        AssertNullArgument("root", () => SemanticModelBuilder.Build((Algorithm)null!));
        AssertNullArgument("parseResult", () => SemanticModelBuilder.Build((ParseResult)null!));
        AssertNullArgument("source", () => Lexer.Tokenize(null!));
        AssertNullArgument("text", () => Lexer.IsValidIdentifier(null!));
        AssertNullArgument("result", () => OutputFormatters.Exact.Format(null!));
        AssertNullArgument("source", () => CodeLink.Encode(null!));
        AssertNullArgument("payload", () => CodeLink.Decode(1, null!));
        AssertNullArgument("link", () => CodeLink.TryGetPayload(null!, out _, out _));
        AssertNullArgument("link", () => CodeLink.DecodeLink(null!));
    }

    // ── Code links are library-produced results over a small static API ──────

    [Fact]
    public void CodeLinkResults_AreProducedByTheLibrary_NeverConstructedByAHost()
    {
        // Like RunResult: no public or protected ordinary constructor on the roots or their
        // variants, and no settable payload, so a host cannot build a Link without a payload
        // or a Program the checks did not accept.
        Type[] roots = [typeof(CodeLinkEncoding), typeof(CodeLinkDecoding)];
        var types = roots.Concat(roots.SelectMany(root => root.GetNestedTypes())).ToList();
        Assert.Equal(8, types.Count);

        foreach (var type in types)
        {
            var reachable = type.GetConstructors(BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance)
                .Where(constructor => constructor.IsPublic || constructor.IsFamily || constructor.IsFamilyOrAssembly)
                .Where(constructor => !IsCopyConstructor(constructor, type))
                .ToList();
            Assert.True(reachable.Count == 0, $"{type.FullName} has a constructor a consumer can reach.");
            Assert.All(
                type.GetProperties(BindingFlags.Public | BindingFlags.Instance | BindingFlags.DeclaredOnly),
                property => Assert.True(property.SetMethod is null, $"{type.FullName}.{property.Name} has a setter."));
        }

        var link = Assert.IsType<CodeLinkEncoding.Link>(CodeLink.Encode("100 - 3 * 5 ^ 2"));
        Assert.Equal(1, link.Format);
        Assert.Equal("4MWjDBlNE4PH", link.Payload);
        Assert.Equal("https://katlang.org/#1/4MWjDBlNE4PH", link.Url);
        Assert.Equal("100 - 3 * 5 ^ 2", Assert.IsType<CodeLinkDecoding.Program>(CodeLink.DecodeLink(link.Url)).Source);
        Assert.Equal(CodeLinkRefusal.NotACodeLink, Assert.IsType<CodeLinkDecoding.Refused>(CodeLink.DecodeLink("https://katlang.org/")).Reason);

        static bool IsCopyConstructor(ConstructorInfo constructor, Type type)
            => constructor.GetParameters() is [var parameter] && parameter.ParameterType == type;
    }

    [Fact]
    public async Task AsynchronousEntryPoints_DeliverArgumentValidationThroughTheTask()
    {
        await AssertNullArgumentThroughTask("source", () => KatLangEngine.RunAsync(null!));
        await AssertNullArgumentThroughTask("source", () => KatLangEngine.EvaluateToAtomsAsync(null!));
        await AssertNullArgumentThroughTask("source", () => Parser.ParseAsync(null!));
        await AssertNullArgumentThroughTask("expr", () => Evaluator.RunAsync(null!));
        await AssertNullArgumentThroughTask("expr", () => Evaluator.RunFlatAsync(null!));
        await AssertNullArgumentThroughTask(
            "hostOperations",
            () => Evaluator.RunAsync(new Expr.Num(1), (HostOperations)null!, null, null, CancellationToken.None));
    }

    [Fact]
    public void HostConstructedValuesAndErrors_RejectNullsWhereTheyAreBuilt()
    {
        AssertNullArgument("Value", () => new Result.Str(null!));
        AssertNullArgument("Value", () => new Result.Str("text") with { Value = null! });
        AssertNullArgument("items", () => new Result.SequenceValue(null!));
        AssertNullArgument("items", () => new Result.ListValue(null!));

        Assert.Equal("items", Assert.Throws<ArgumentException>(() => new Result.SequenceValue([new Result.Atom(1), null!])).ParamName);
        Assert.Equal("items", Assert.Throws<ArgumentException>(() => new Result.ListValue([null!])).ParamName);
        Assert.Equal("errors", Assert.Throws<ArgumentException>(() => new KatLangException([null!])).ParamName);
    }

    [Fact]
    public void KatLangException_SnapshotsItsErrors()
    {
        var failure = Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run("1 / 0"));
        var errors = new List<KatLangError>(failure.Errors);

        var exception = new KatLangException(errors);
        errors.Clear();

        Assert.Equal(failure.Errors, exception.Errors);
        Assert.Contains("zero", exception.Message, StringComparison.OrdinalIgnoreCase);
    }

    /// <summary>
    /// A published result is immutable: its collections are read-only views, so a host that
    /// downcasts one (or shares a cached result) cannot change it — not even element-wise, as a
    /// raw array would allow despite reporting <c>IsReadOnly</c>.
    /// </summary>
    [Fact]
    public void PublishedResultCollections_AreReadOnly()
    {
        var success = Assert.IsType<RunResult.Success>(KatLangEngine.Run("1, [2, 3]"));
        AssertReadOnly(success.HostAtoms());
        AssertReadOnly(success.OutputRows);
        AssertReadOnly(success.OutputRowCounts);
        AssertReadOnly(Assert.IsType<RunResult.ParseFailure>(KatLangEngine.Run("1 +")).Errors);
        AssertReadOnly(Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run("1 / 0")).Errors);
        AssertReadOnly(Parser.Parse("1 +").Diagnostics);
        AssertReadOnly(KatLangEngine.EvaluateToAtoms("1, 2"));
        AssertReadOnly(Evaluator.RunFlat(new Expr.Num(1)).Value);

        static void AssertReadOnly<T>(IReadOnlyList<T> list)
        {
            Assert.NotEmpty(list);
            if (list is not IList<T> writable)
                return;

            Assert.True(writable.IsReadOnly, $"{list.GetType().Name} is writable through IList<T>.");
            Assert.ThrowsAny<NotSupportedException>(() => writable[0] = writable[0]);
        }
    }

    // ── Configuration carries no run state ───────────────────────────────────

    [Fact]
    public void AllowedHosts_IsSnapshottedWhenTheOptionsAreInitialized()
    {
        var hosts = new List<string> { "example.org" };
        var options = new RunOptions { AllowedHosts = hosts };

        hosts.Add(" ");
        hosts[0] = "evil.example";

        Assert.Equal(["example.org"], options.AllowedHosts!);
        Assert.IsType<RunResult.Success>(KatLangEngine.Run("1", options));
    }

    /// <summary>
    /// Admitting every host is one typed, off-by-default option of the public surface — never a
    /// magic entry of <see cref="RunOptions.AllowedHosts"/> — and it only lifts the host list:
    /// a consumer reaches it, and its contradiction with a list, through the public API alone.
    /// </summary>
    [Fact]
    public async Task AllowAnyHost_IsATypedOptIn_ThatAdmitsAnyHttpsHost_AndNothingElse()
    {
        var property = typeof(RunOptions).GetProperty(nameof(RunOptions.AllowAnyHost))!;
        Assert.Equal(typeof(bool), property.PropertyType);
        Assert.False(new RunOptions().AllowAnyHost);
        Assert.Null(new RunOptions { AllowAnyHost = true }.AllowedHosts);

        var requested = new List<string>();
        ValueTask<string> Download(string url, CancellationToken cancellationToken)
        {
            requested.Add(url);
            return ValueTask.FromResult("public V = 42");
        }

        const string program = "M = load('https://modules.example.net/lib.kat')\nM.V";

        // Default: the list (katlang.org) refuses the host, and the downloader is not asked.
        var refused = await KatLangEngine.RunAsync(program, new RunOptions { DownloadCode = Download });
        Assert.Equal(KatLangErrorCode.InvalidLoadUrl, Assert.Single(Assert.IsType<RunResult.ParseFailure>(refused).Errors).Code);
        Assert.Empty(requested);

        // A wildcard entry is not the option: it admits nothing.
        var wildcard = await KatLangEngine.RunAsync(program, new RunOptions { DownloadCode = Download, AllowedHosts = ["*"] });
        Assert.IsType<RunResult.ParseFailure>(wildcard);
        Assert.Empty(requested);

        // The option admits the host, in the canonical form the downloader always receives.
        var admitted = await KatLangEngine.RunAsync(program, new RunOptions { DownloadCode = Download, AllowAnyHost = true });
        Assert.Equal("42", Assert.IsType<RunResult.Success>(admitted).ToDisplayString());
        Assert.Equal(["https://modules.example.net/lib.kat"], requested);

        // It lifts the host list only: plain HTTP is still refused before the downloader.
        var plainHttp = await KatLangEngine.RunAsync(
            "M = load('http://modules.example.net/lib.kat')\nM.V", new RunOptions { DownloadCode = Download, AllowAnyHost = true });
        Assert.IsType<RunResult.ParseFailure>(plainHttp);
        Assert.Single(requested);

        // And it cannot be combined with a list.
        var contradiction = new RunOptions { AllowAnyHost = true, AllowedHosts = ["katlang.org"] };
        Assert.Equal(nameof(RunOptions.AllowAnyHost), Assert.Throws<ArgumentException>(() => KatLangEngine.Run("1", contradiction)).ParamName);
        Assert.Equal(nameof(RunOptions.AllowAnyHost), Assert.Throws<ArgumentException>(() => Parser.Parse("1", contradiction)).ParamName);
    }

    [Fact]
    public void ReusedOptions_CarryNoStateFromEarlierRuns()
    {
        var options = new RunOptions { RandomSeed = 11, MaxDecimalPlaces = 2 };
        const string program = "Math.RandomInt(1, 1000), 1 / 7";
        var first = KatLangEngine.Run(program, options).ToDisplayString();

        // A run whose program declares its own (smaller) MaxDecimalPlaces, then a failing run,
        // between two identical runs: neither leaves anything behind in the shared options
        // object. The source and host maximums compose by their minimum (Q-10 D-F).
        Assert.Equal("0.1", KatLangEngine.Run("MaxDecimalPlaces = 1\n1 / 7", options).ToDisplayString());
        Assert.Equal("0.14", KatLangEngine.Run("MaxDecimalPlaces = 6\n1 / 7", options).ToDisplayString());
        Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run("1 / 0", options));

        Assert.Equal(first, KatLangEngine.Run(program, options).ToDisplayString());
        Assert.EndsWith("0.14", first, StringComparison.Ordinal);
        Assert.Equal(11, options.RandomSeed);
        Assert.Equal(2, options.MaxDecimalPlaces);
        Assert.Null(options.MinDecimalPlaces);
    }

    // ── Decimal places: the host half of the contract, through the public surface only ──

    [Fact]
    public void DecimalPlaces_AreTwoIndependentNullableHostSettings_WithOneRangeOwner()
    {
        Assert.Equal(99, RunOptions.DecimalPlacesLimit);

        var none = new RunOptions();
        Assert.Null(none.MinDecimalPlaces);
        Assert.Null(none.MaxDecimalPlaces);

        // Neither is defaulted from the other; 0 is a real setting, distinct from null.
        Assert.Null(new RunOptions { MinDecimalPlaces = 2 }.MaxDecimalPlaces);
        Assert.Null(new RunOptions { MaxDecimalPlaces = 2 }.MinDecimalPlaces);
        Assert.Equal(0, new RunOptions { MinDecimalPlaces = 0 }.MinDecimalPlaces);
        Assert.Equal(RunOptions.DecimalPlacesLimit, new RunOptions { MaxDecimalPlaces = RunOptions.DecimalPlacesLimit }.MaxDecimalPlaces);

        // Each value's own range is checked when the options are initialized: rejected, never clamped.
        foreach (var invalid in new[] { -1, RunOptions.DecimalPlacesLimit + 1, int.MinValue, int.MaxValue })
        {
            Assert.Equal(
                nameof(RunOptions.MinDecimalPlaces),
                Assert.Throws<ArgumentOutOfRangeException>(() => new RunOptions { MinDecimalPlaces = invalid }).ParamName);
            Assert.Equal(
                nameof(RunOptions.MaxDecimalPlaces),
                Assert.Throws<ArgumentOutOfRangeException>(() => new RunOptions { MaxDecimalPlaces = invalid }).ParamName);
        }
    }

    [Fact]
    public async Task DecimalPlaces_AnInconsistentHostPair_IsRejectedWhereARunBegins_NotAtInitialization()
    {
        // Initialization never judges the pair, in either order ...
        var inconsistent = new RunOptions { MinDecimalPlaces = 5, MaxDecimalPlaces = 3 };
        _ = new RunOptions { MaxDecimalPlaces = 3, MinDecimalPlaces = 5 };

        // ... a run does, before parsing: the same exception for a source that cannot even parse,
        // thrown by the synchronous entry points and delivered through the task by the async ones.
        foreach (var source in new[] { "1 / 3", "1 +" })
        {
            Assert.Equal("options", Assert.Throws<ArgumentException>(() => KatLangEngine.Run(source, inconsistent)).ParamName);
            Assert.Throws<ArgumentException>(() => KatLangEngine.EvaluateToAtoms(source, inconsistent));
            var pending = KatLangEngine.RunAsync(source, inconsistent);
            await Assert.ThrowsAsync<ArgumentException>(() => pending);
            await Assert.ThrowsAsync<ArgumentException>(() => KatLangEngine.EvaluateToAtomsAsync(source, inconsistent));
        }

        // The parser does not evaluate or display, so it ignores both settings.
        Assert.False(Parser.Parse("1 / 3", inconsistent).HasErrors);

        // Equal values are a fixed number of places, not a conflict.
        Assert.Equal("0.33", KatLangEngine.Run("1 / 3", new RunOptions { MinDecimalPlaces = 2, MaxDecimalPlaces = 2 }).ToDisplayString());
    }

    [Fact]
    public void DecimalPlaces_AConflictAcrossOrigins_IsTheRunsStructuredFailure()
    {
        // The host supplies only a maximum; the program declares only a minimum above it.
        var failure = Assert.IsType<RunResult.EvalFailure>(
            KatLangEngine.Run("MinDecimalPlaces = 4\n1 / 7", new RunOptions { MaxDecimalPlaces = 2 }));
        var error = Assert.Single(failure.Errors);
        Assert.Equal(KatLangErrorCode.IllegalInEval, error.Code);
        Assert.Contains("the minimum is 4 (from the program)", error.Message, StringComparison.Ordinal);
        Assert.Contains("the maximum is 2 (from the host)", error.Message, StringComparison.Ordinal);
        Assert.Equal(new SourceSpan(new SourcePosition(1, 1), new SourcePosition(1, 17)), error.Span);

        // The program's own pair: the same failure whatever the host supplies.
        foreach (var options in new RunOptions?[] { null, new() { MinDecimalPlaces = 0 }, new() { MaxDecimalPlaces = 99 } })
        {
            var own = Assert.IsType<RunResult.EvalFailure>(
                KatLangEngine.Run("MinDecimalPlaces = 5\nMaxDecimalPlaces = 3\n1 / 7", options));
            Assert.Equal(KatLangErrorCode.IllegalInEval, Assert.Single(own.Errors).Code);
        }
    }

    [Fact]
    public void WithHostDecimalPlaces_ReappliesBothHostSettings_WithoutRunningAgain()
    {
        var calls = 0;
        var operations = HostOperations.Create(HostOperation.Create("Count", (_, _) =>
        {
            calls++;
            return new Result.Atom(10);
        }));
        var original = Assert.IsType<RunResult.Success>(
            KatLangEngine.Run("MinDecimalPlaces = 1\nCount(), 1 / 7", new RunOptions { HostOperations = operations }));
        Assert.Equal(1, calls);

        var fixedTwo = Assert.IsType<RunResult.Success>(original.WithHostDecimalPlaces(null, 2));
        Assert.Equal(
            KatLangEngine.Run("MinDecimalPlaces = 1\n10, 1 / 7", new RunOptions { MaxDecimalPlaces = 2 }).ToDisplayString(),
            fixedTwo.ToDisplayString());
        Assert.Same(original.Value, fixedTwo.Value);
        // The numeric projection is requested, never stored: both results answer it from the one
        // shared value, and no request runs the program again (the call count below).
        Assert.Equal(new Decimal128[] { 10 }, original.HostAtoms().Take(1));
        Assert.Equal(original.HostAtoms(), fixedTwo.HostAtoms());
        Assert.Same(original.Root, fixedTwo.Root);

        // The pair REPLACES the previous host pair; null removes a host setting.
        Assert.Equal(original.ToDisplayString(), fixedTwo.WithHostDecimalPlaces(null, null).ToDisplayString());

        // A conflicting effective pair is the EvalFailure a fresh run returns; the original stays usable.
        var conflict = Assert.IsType<RunResult.EvalFailure>(original.WithHostDecimalPlaces(null, 0));
        Assert.Equal(KatLangErrorCode.IllegalInEval, Assert.Single(conflict.Errors).Code);
        Assert.Same(conflict, conflict.WithHostDecimalPlaces(null, 5));
        Assert.IsType<RunResult.Success>(original.WithHostDecimalPlaces(0, 5));

        // Host arguments are validated for every variant: the range, and the host's own pair.
        foreach (var run in new RunResult[] { original, conflict, KatLangEngine.Run("1 +") })
        {
            Assert.Equal("min", Assert.Throws<ArgumentOutOfRangeException>(() => run.WithHostDecimalPlaces(-1, null)).ParamName);
            Assert.Equal("max", Assert.Throws<ArgumentOutOfRangeException>(() => run.WithHostDecimalPlaces(null, 100)).ParamName);
            Assert.Throws<ArgumentException>(() => run.WithHostDecimalPlaces(5, 3));
        }

        Assert.Equal(1, calls);
    }

    // ── The package a consumer receives ──────────────────────────────────────

    [Fact]
    public void Package_ShipsItsXmlDocumentation()
    {
        var path = Path.ChangeExtension(KatLangAssembly.Location, ".xml");
        Assert.True(File.Exists(path), $"{path} is missing: consumers would get no IntelliSense documentation.");

        var documented = XDocument.Load(path)
            .Descendants("member")
            .Select(static member => (string?)member.Attribute("name"))
            .OfType<string>()
            .ToHashSet(StringComparer.Ordinal);

        string[] contractMembers =
        [
            "T:KatLang.KatLangEngine",
            "M:KatLang.KatLangEngine.Run(System.String,KatLang.RunOptions)",
            "M:KatLang.KatLangEngine.RunAsync(System.String,KatLang.RunOptions)",
            "M:KatLang.KatLangEngine.EvaluateToAtoms(System.String,KatLang.RunOptions)",
            "M:KatLang.RunResult.Success.TryGetHostAtoms(System.Collections.Generic.IReadOnlyList{System.Numerics.Decimal128}@,KatLang.KatLangError@,System.Threading.CancellationToken)",
            "T:KatLang.RunOptions",
            "P:KatLang.RunOptions.RandomSeed",
            "P:KatLang.RunOptions.MinDecimalPlaces",
            "P:KatLang.RunOptions.MaxDecimalPlaces",
            "F:KatLang.RunOptions.DecimalPlacesLimit",
            "M:KatLang.RunResult.WithHostDecimalPlaces(System.Nullable{System.Int32},System.Nullable{System.Int32})",
            "P:KatLang.RunOptions.EvaluationCancellationToken",
            "P:KatLang.RunOptions.SourceProcessingCancellationToken",
            "P:KatLang.RunOptions.AllowedHosts",
            "P:KatLang.RunOptions.AllowAnyHost",
            "T:KatLang.RunResult",
            "T:KatLang.Result",
            "T:KatLang.HostOperation",
            "T:KatLang.KatLangError",
            "P:KatLang.KatLangError.Message",
            "P:KatLang.KatLangError.Code",
            "P:KatLang.KatLangError.InnermostEvalError",
            "T:KatLang.KatLangException",
            "T:KatLang.DiagnosticSeverity",
            "T:KatLang.Parser",
            "M:KatLang.Parser.Parse(System.String)",
            "M:KatLang.Evaluator.Run(KatLang.Expr)",
            "T:KatLang.Formatting.OutputFormatter",
        ];

        Assert.All(contractMembers, member => Assert.Contains(member, documented));
    }

    [Fact]
    public void Assembly_IsMarkedTrimmable_ForNativeAotConsumers()
        => Assert.Contains(
            KatLangAssembly.GetCustomAttributes<AssemblyMetadataAttribute>(),
            static attribute => attribute.Key == "IsTrimmable" && attribute.Value == "True");

    /// <summary>
    /// Every C# example of the README and the .NET guide compiles, as a consumer, against the
    /// public surface: each fence becomes one method (its <c>using</c> directives hoisted, and
    /// <c>source</c> / <c>result</c> supplied as parameters where a fragment reads them without
    /// declaring them). A removed or renamed API therefore cannot linger in the documentation.
    /// </summary>
    [Fact]
    public void DocumentationCSharpExamples_CompileAgainstThePublicSurface()
    {
        // Each document with the fewest C# examples it is expected to keep.
        (string Document, int MinimumExamples)[] documents = [("README.md", 1), ("docs/dotnet.md", 10)];

        var directives = new SortedSet<string>(StringComparer.Ordinal)
        {
            "using System;",
            "using System.Collections.Generic;",
            "using System.Linq;",
            "using System.Threading;",
            "using System.Threading.Tasks;",
        };
        var methods = new StringBuilder();
        var index = 0;
        foreach (var (document, minimumExamples) in documents)
        {
            var text = File.ReadAllText(Path.Combine(RepoRoot.Find(), document)).ReplaceLineEndings("\n");
            var fences = Regex.Matches(text, @"^```c#\n(?<body>.*?)^```", RegexOptions.Multiline | RegexOptions.Singleline);
            Assert.True(fences.Count >= minimumExamples, $"Expected the C# examples of {document}, found {fences.Count}.");

            foreach (Match fence in fences)
            {
                var lines = fence.Groups["body"].Value.Split('\n');
                foreach (var line in lines.Where(IsUsingDirective))
                    directives.Add(line.Trim());

                var body = string.Join('\n', lines.Where(line => !IsUsingDirective(line)));
                var parameters = new List<string>();
                if (Reads(body, "source") && !Declares(body, "source"))
                    parameters.Add("string source");
                if (Reads(body, "result") && !Declares(body, "result"))
                    parameters.Add("KatLang.RunResult result");

                methods.Append("    public static async Task Example").Append(index++).Append('(')
                    .Append(string.Join(", ", parameters)).Append(")\n    {\n")
                    .Append(body).Append("\n        await Task.CompletedTask;\n    }\n\n");
            }
        }

        var source = string.Join('\n', directives) + "\n\npublic static class DocumentationExamples\n{\n" + methods + "}\n";
        var compilation = ConsumerCompiler.Compile(source, "documentation-examples");

        Assert.True(
            compilation.ExitCode == 0 && compilation.Diagnostics.Count == 0,
            "The C# examples of the README and the .NET guide must compile against the public package surface:\n" + compilation.Output);

        static bool IsUsingDirective(string line) => Regex.IsMatch(line, @"^\s*using\s+[A-Za-z_][\w.]*\s*;\s*$");
        static bool Reads(string body, string name) => Regex.IsMatch(body, $@"\b{name}\b");
        static bool Declares(string body, string name) => Regex.IsMatch(body, $@"\b(var|string|RunResult)\s+{name}\b");
    }

    /// <summary>
    /// The maintained, host-facing documents never name an API the audit removed or made
    /// internal. History may: the design documents and the alignment manifest record the
    /// removals, so they are deliberately not scanned.
    /// </summary>
    [Fact]
    public void MaintainedDocs_NeverNameARemovedOrInternalApi()
    {
        string[] documents =
        [
            "README.md",
            "docs/dotnet.md",
            "docs/cli.md",
            "tutorial.md",
            ".github/agents/katlang-generator.agent.md",
            "docs/prompts/katlang-generator.txt",
        ];
        string[] retiredNames =
        [
            "EvaluateToString",
            "SyntaxWalker",
            "EnumerateIdentifierOccurrences",
            "EnumerateDeclarationOccurrences",
            "EnumeratePropertyInfos",
            "RequiredNormalParameterCount",
            "CallableSignature",
            "CallableBindingPlan",
            "ToHostAtoms",
            "LanguageAtoms",
        ];

        var root = RepoRoot.Find();
        foreach (var document in documents)
        {
            var text = File.ReadAllText(Path.Combine(root, document));
            foreach (var name in retiredNames)
                Assert.False(text.Contains(name, StringComparison.Ordinal), $"{document} still names `{name}`, which is not public API.");
        }
    }

    // ── Helpers ──────────────────────────────────────────────────────────────

    private static void AssertNullArgument(string parameterName, Func<object?> action)
        => Assert.Equal(parameterName, Assert.Throws<ArgumentNullException>(action).ParamName);

    private static async Task AssertNullArgumentThroughTask(string parameterName, Func<Task> start)
    {
        Task task;
        try
        {
            task = start();
        }
        catch (Exception exception)
        {
            Assert.Fail($"The asynchronous entry point threw {exception.GetType().Name} synchronously instead of faulting its task.");
            return;
        }

        var failure = await Assert.ThrowsAsync<ArgumentNullException>(() => task);
        Assert.Equal(parameterName, failure.ParamName);
    }
}
