namespace KatLang.Tests;

internal enum ModuleLeanExclusion { FrontEndRejected, LoadRefused, DeferredRegion }

internal sealed record ModuleDifferentialCase(
    string Id, string Rule, string Source, string Expected, string[] Fetches,
    ModuleLeanExclusion? Exclusion = null, DiagnosticCode? Diagnostic = null, SourceSpan? Span = null,
    SharedErrorPayload? Payload = null, string[]? ParseFetches = null);

/// <summary>
/// Hand-pinned examples from ModuleIdentityTests, ModuleHygieneTests, the Q-60 witnesses of
/// ModuleCapabilityTransparencyTests and the enclosing-inference witness of FixedVerdictTests.
/// </summary>
internal static class ModuleDifferentialCorpus
{
    private const string Tick = "https://mods.test/t.kat";
    private const string TickAlias = "https://MODS.test:443/./t.kat#alias";
    private const string TickTwin = "https://mods.test/t2.kat";
    private const string Nested = "https://mods.test/nest.kat";
    private const string Sum = "https://mods.test/sum.kat";
    private const string F = "https://mods.test/f.kat";
    private const string FTwin = "https://mods.test/f2.kat";
    private const string Missing = "https://mods.test/missing.kat";
    private const string Catalog = "https://mods.test/catalog.kat";
    private const string Stamp = "https://mods.test/stamp.kat";
    private const string StampAlias = "https://MODS.test:443/./stamp.kat#alias";
    private const string Priced = "https://mods.test/priced.kat";
    private const string Inference = "https://mods.test/inference.kat";
    private const string TickText = "public T = tick()";
    private const string SumText = "public V = sum((1, 2))";
    private const string FText = "public F(v) = v * 10";

    // Q-60's module: one public member and one output row that needs no input.
    private const string CatalogText = "public Currency = 'EUR'\n10";

    // Its output row computes with its own ticked member, so the row shows which declaration it belongs to.
    private const string StampText = "public Serial = tick()\nSerial * 100";

    // Its output row needs an input: `x` is defined nowhere in the module, so the module itself takes it
    // (Q-31 H-P). The name is deliberately the one the loading definitions bind.
    private const string PricedText = "public Price(n) = n * 10\nPrice(x)";

    // Its `k` is nearer to `Y` than the program's `P.k`, and has no member `foo`.
    private const string InferenceText = "public k = 5";

    private static readonly (string Url, string Source)[] Files =
    [
        (Tick, TickText), (TickTwin, TickText), (Nested, $"S = load('{Tick}')\npublic T2 = S.T"),
        (Sum, SumText), (F, FText), (FTwin, FText),
        (Catalog, CatalogText), (Stamp, StampText), (Priced, PricedText), (Inference, InferenceText),
    ];

    internal static ModuleRouteAgreement.Modules Server(bool reverseFiles = false)
        => new(reverseFiles ? Files.Reverse().ToArray() : Files);

    private const string DirectHolder = $"A = load('{TickAlias}')";
    private const string NestedHolder = $"N = load('{Nested}')";
    private const string ReadMembers = "A.T, N.T2, A.T()";
    private const string CallerShadow = "sum(xs) = 999";
    private const string Fallback = "K(q) = q.F\nK(1)";
    private static string OpenProviders(string second, string use)
        => $"open A, B\nA = load('{F}')\nB = load('{second}')\n{use}";

    // Q-60: `Catalog` is the module holder, and `Quote(x)` keeps its written list and holds the same module
    // as one nested block.
    private static string HolderBesideDefinition(string holderUrl, string definitionUrl, string rest)
        => $"Catalog = load('{holderUrl}')\nQuote(x) = load('{definitionUrl}')\n{rest}";

    // Each URL in Fetches denotes one request. The parse and run use independent servers.
    internal static readonly IReadOnlyList<ModuleDifferentialCase> Cases =
    [
        new("same_url", "Q-32 I-U", $"{DirectHolder}\n{NestedHolder}\n{ReadMembers}",
            "ok raw=S[1, 1, 2] n=3", [Tick, Nested]),
        new("nested_first", "Q-32 I-U", $"{NestedHolder}\n{DirectHolder}\n{ReadMembers}",
            "ok raw=S[1, 1, 2] n=3", [Tick, Nested]),
        new("distinct_url", "Q-32 I-U", $"A = load('{TickTwin}')\n{NestedHolder}\n{ReadMembers}",
            "ok raw=S[1, 2, 3] n=3", [TickTwin, Nested, Tick]),

        new("module_shadow", "Q-31 H-P", $"{CallerShadow}\nM = load('{Sum}')\nM.V", "ok raw=3 n=1", [Sum]),
        new("inline_shadow", "Q-31 H-P", $"{CallerShadow}\nM = {{ {SumText} }}\nM.V", "ok raw=999 n=1", []),

        new("one_provider", "Q-32 I-U, Q-19 D-I", OpenProviders(F, Fallback), "ok raw=10 n=1", [F]),
        new("two_providers", "Q-32 I-U, Q-29 A-U", OpenProviders(FTwin, Fallback), "err ambiguousOpen", [F, FTwin],
            Payload: new("ambiguousOpen", ["F"], [])),
        new("written_ambiguity", "Q-29 A-U", OpenProviders(FTwin, "F"), "parse", [F, FTwin],
            ModuleLeanExclusion.FrontEndRejected, DiagnosticCode.AmbiguousOpen, new(4, 1, 4, 2)),
        new("missing_module", "load refusal", $"M = load('{Missing}')\nM.T", "parse", [Missing],
            ModuleLeanExclusion.LoadRefused, DiagnosticCode.LoadFetchFailed, new(1, 5, 1, 42)),
        new("selected_branch", "Q-71", $"F(0) = 0\nF(k) = {{\n    M = load('{Tick}')\n    M.T + k * 0\n}}\nF(1)",
            "ok raw=1 n=1", [Tick], ModuleLeanExclusion.DeferredRegion, ParseFetches: []),

        // Q-60 (recorded 2026-11-29), the decision's program. The member rows tell the two structures apart:
        // `Catalog.Currency` is the module's member, while `Quote` declares none, so `Quote.Currency` is the
        // ordinary structural miss and calls the program's `Currency(Quote)`. `Quote(3)` returns the output of
        // the module `Quote` holds. Had loading copied the module's members into `Quote`, the second row would
        // be 'EUR'.
        new("holder_and_definition", "Q-60",
            HolderBesideDefinition(Catalog, Catalog, "Currency(item) = 'fallback'\nCatalog.Currency, Quote.Currency, Quote(3)"),
            "ok raw=S['EUR', 'fallback', 10] n=3", [Catalog]),
        // The nested block is the declaration the holder holds, under either spelling of its address: the output
        // row of the held module computes with the tick the holder's member cached, in two fresh calls of
        // `Quote`, and only the explicit member call draws again. A second declaration would draw its own tick.
        new("definition_shares_module", "Q-60, Q-32 I-U",
            HolderBesideDefinition(StampAlias, Stamp, "Catalog.Serial, Quote(3), Quote(4), Catalog.Serial()"),
            "ok raw=S[1, 100, 100, 2] n=4", [Stamp]),

        // Price takes one argument independently of the module's own input. Call Price directly, call the
        // holder to supply the module's input, and pass Quote's parameter explicitly to Price.
        new("explicit_member_argument", "Q-60, Q-31 H-P",
            $"Catalog = load('{Priced}')\nQuote(x) = Catalog.Price(x)\nCatalog.Price(3), Catalog(3), Quote(3)",
            "ok raw=S[30, 30, 30] n=3", [Priced]),
        // Loading passes none. `Quote(3)` binds the definition's own `x`, and the module it holds is a written
        // block that still needs its input: the block arm of the one zero-argument value-demand law (Lean
        // `zeroArgumentDemandError?`), naming the block's own parameter. The module's text written inline in the
        // definition would read the definition's `x` and give 30.
        new("no_implicit_argument", "Q-60, Q-31 H-P", HolderBesideDefinition(Priced, Priced, "Quote(3)"),
            "err unresolvedImplicitParams", [Priced], Payload: new("unresolvedImplicitParams", ["x"], [])),
        // The same law's property arm: a bare read of the holder supplies nothing either.
        new("holder_needs_argument", "Q-31 H-P", $"Catalog = load('{Priced}')\nCatalog",
            "err arity", [Priced], Payload: new("arity", [], [1, 0])),

        // The completed form of MOD-10's witness, read at the root: a module opened in `Y` gives `Outer` a parameter that
        // the closed `G` captures. `Y.X` is the module's 5, which has no `foo`, so `Y.X.foo` falls back to a name nothing
        // binds, and `Outer` infers it. `Seven` takes any number of arguments: `G()` reads it with none and the fallback
        // calls it on `Y.X`, so the sum is 7 + 7. Were `Y.X` the program's `P.k`, which has a `foo`, `Outer` would infer
        // nothing, and `G` would name nothing. When a clause reports that is C#'s alone (FixedVerdictTests).
        new("enclosing_inference", "PAR-03, DOT-05; MOD-10's completed program",
            $"open P\nP = {{\n    public k = {{\n        public foo = 1\n        0\n    }}\n    0\n}}\n"
            + $"Outer = {{\n    Y = {{\n        open '{Inference}'\n        public X = k\n        0\n    }}\n    G() = foo\n    G() + Y.X.foo\n}}\n"
            + "Seven(*xs) = 7\nOuter(Seven)",
            "ok raw=14 n=1", [Inference]),
    ];
}
