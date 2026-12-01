using System.Text;
using System.Text.RegularExpressions;
using System.Xml.Linq;

namespace KatLang.Tests;

/// <summary>
/// The documentation hosts read states the owner's Q-09 decisions (October 2026) and none of the
/// claims they retired (X-34). Q-09a: host-stack headroom is not a semantic quantity — whether the
/// host-stack backstop stops a run depends on the route, genuine suspension, the thread and its
/// stack size, the build, the runtime and its JIT state, and the platform; KatLang promises the
/// error kind <see cref="EvalError.EvaluationStackExhausted"/>, never a recursion depth, and the
/// async twin can stop both shallower and deeper than the synchronous evaluator. Q-09b: limits
/// observe a run; they never choose how it runs.
///
/// <para>The checked file is the compiled <c>KatLang.xml</c> that ships beside the assembly (and in
/// the package), so a documentation edit that reintroduces a retired claim — a fixed
/// stack-calibration ratio, "the async twin always stops earlier", a budget that selects another
/// evaluator — fails this suite. Phrases are matched on the rendered text (a <c>cref</c> renders as
/// its simple name), case-insensitively.</para>
///
/// <para>The same file states what the aggregate source limit charges (MOD-09) in three public entries:
/// the type's <c>Aggregate source</c> bullet, <see cref="SourceProcessingLimits.MaxSupportedAggregateSourceLength"/>
/// and <see cref="SourceProcessingLimits.MaxAggregateSourceLength"/>. Each check covers the root source,
/// module text accepted for parsing, and the distinct resolved modules charged at each cached splice.</para>
/// </summary>
public class LimitDocumentationContractTests
{
    private static readonly Lazy<IReadOnlyDictionary<string, XElement>> MemberElements = new(LoadMemberElements);

    private static readonly Lazy<IReadOnlyDictionary<string, string>> Members = new(
        () => MemberElements.Value.ToDictionary(entry => entry.Key, entry => Render(entry.Value), StringComparer.Ordinal));

    [Fact]
    public void MaxSupportedDepth_IsASemanticBound_NotAStackCalibration()
    {
        var doc = Member("F:KatLang.EvaluationLimits.MaxSupportedDepth");
        AssertContains(doc, "deterministic SEMANTIC bound");
        AssertContains(doc, "NOT a measure of host-stack capacity");
        AssertContains(doc, "promises that error kind, never a recursion depth");
        AssertNoStackCalibration(doc);
    }

    [Fact]
    public void MaxDepth_SeparatesTheBackstop_AndStatesBothRouteDirections()
    {
        var doc = Member("P:KatLang.EvaluationLimits.MaxDepth");
        AssertContains(doc, "host-stack backstop is separate from this limit");
        AssertContains(doc, "SHALLOWER");
        AssertContains(doc, "DEEPER");
        AssertContains(doc, "never depends on which limits are configured");
        AssertNoStackCalibration(doc);
    }

    [Fact]
    public void AsyncEntryPoints_StateBothRouteDirections_AndLimitIndependence()
    {
        // Every public async overload documented with the recursion-depth paragraph states both
        // directions; at least one must carry it.
        var evaluatorDocs = Members.Value
            .Where(entry => entry.Key.StartsWith("M:KatLang.Evaluator.RunAsync(", StringComparison.Ordinal)
                && entry.Value.Contains("Recursion depth on the async twin path", StringComparison.OrdinalIgnoreCase))
            .Select(entry => entry.Value)
            .ToList();
        Assert.NotEmpty(evaluatorDocs);
        var engineDoc = Member("M:KatLang.KatLangEngine.RunAsync(System.String,KatLang.RunOptions)");
        foreach (var doc in evaluatorDocs.Append(engineDoc))
        {
            AssertContains(doc, "shallower");
            AssertContains(doc, "deeper");
            AssertContains(doc, "never on which");
        }
    }

    [Fact]
    public void EvaluationStackExhausted_IsHostPolicy_NeverAConfiguredLimitEffect()
    {
        var doc = Member("T:KatLang.EvalError.EvaluationStackExhausted");
        AssertContains(doc, "never on which EvaluationLimits are configured");
        AssertContains(doc, "only this error kind is part of the language contract, never a depth");
    }

    [Fact]
    public void LimitDocs_StateThatLimitsObserveARun()
    {
        var type = Member("T:KatLang.EvaluationLimits");
        AssertContains(type, "Limits observe a run; they never choose how it runs.");
        AssertContains(type, "its budget accounting, which internal evaluation strategy runs, or whether it completes");
        AssertContains(type, "writing a limit's default value is the same as leaving it unset");

        var steps = Member("P:KatLang.EvaluationLimits.MaxSteps");
        AssertContains(steps, "Steps are LOGICAL work");
        AssertContains(steps, "charges exactly the same steps at the same points as the generic evaluator");

        var items = Member("P:KatLang.EvaluationLimits.MaxMaterializedItems");
        AssertContains(items, "Slots are counted LOGICALLY");

        var runOptions = Member("P:KatLang.RunOptions.EvaluationLimits");
        AssertContains(runOptions, "Limits observe a run; they never choose how it runs");
    }

    /// <summary>
    /// Pins the shipped description of MOD-09. <see cref="SpliceChargeCompatibilityTests"/> checks the corresponding
    /// charges for shared dependencies, unselected branches, canonical URL aliases and non-ASCII source.
    /// </summary>
    [Fact]
    public void MaxAggregateSourceLength_StatesAcceptedSourceAndTheDistinctResolvedClosureOfACachedSplice()
    {
        var doc = Member("P:KatLang.SourceProcessingLimits.MaxAggregateSourceLength");
        AssertContains(doc, "in UTF-16 code units");
        AssertContains(doc, "the root source");
        AssertContains(doc, "every module text accepted for parsing");
        AssertContains(doc, "each cache-hit splice charges");
        AssertContains(doc, "distinct resolved closure");
        AssertContains(doc, "the module and every module actually spliced while that view was built");
        AssertContains(doc, "each canonical URL once");
    }

    /// <summary>
    /// Pins MOD-09 as the supported ceiling states it. <see cref="SpliceChargeCompatibilityTests"/> checks
    /// which modules belong to a cached closure and how much each splice charges.
    /// </summary>
    [Fact]
    public void MaxSupportedAggregateSourceLength_StatesTheRootAcceptedModuleTextAndTheClosureEveryCachedSpliceCharges()
    {
        var doc = Member("F:KatLang.SourceProcessingLimits.MaxSupportedAggregateSourceLength");
        AssertContains(doc, "the TOTAL source length one run is charged");
        AssertContains(doc, "the main program");
        AssertContains(doc, "every module text accepted for parsing");
        AssertContains(doc, "every further splice of an already-loaded module");
        AssertContains(doc, "in UTF-16 code units");
        AssertContains(doc, "every splice served from the module cache, eager or deferred, " +
            "therefore charges the source of the view's DISTINCT RESOLVED CLOSURE");
        AssertContains(doc, "the module's own text and the text of every module actually spliced while the view was built");
        AssertContains(doc, "each canonical URL once");
        AssertContains(doc, "a dependency written only in a branch that was not selected then is no part of it");
        AssertContains(doc, "two URLs that serve identical text are two modules");
        AssertContains(doc, "every splice charges the whole closure again");
        AssertContains(doc, "charged once per splice of that view and never once per path");
    }

    /// <summary>
    /// Pins MOD-09 as the type's <c>Aggregate source</c> bullet states it. The assertions read that bullet alone,
    /// because the type's other bullets and paragraphs also name the main program, the modules a run loads and its
    /// splices. <see cref="SourceProcessingLimitsTests.CachedRepeatedModule_IsDownloadedOnce_ButEverySpliceChargesTheAggregate"/>
    /// checks that a repeated load downloads nothing and is still charged, and
    /// <see cref="SpliceChargeCompatibilityTests"/> checks what each splice charges.
    /// </summary>
    [Fact]
    public void AggregateSourceBullet_StatesTheMainProgramAcceptedModuleTextAndTheDistinctModulesEveryCachedSpliceCharges()
    {
        var bullet = Bullet("T:KatLang.SourceProcessingLimits", "Aggregate source");
        AssertContains(bullet, "Aggregate source (MaxAggregateSourceLength) bounds the TOTAL source one run is CHARGED");
        AssertContains(bullet, "the main program");
        AssertContains(bullet, "every module text accepted for parsing");
        AssertContains(bullet, "every further SPLICE of a module the run has already loaded");
        AssertContains(bullet, "a repeated load of a cached URL charges the source of the distinct modules that module's view resolved");
        AssertContains(bullet, "the module itself and every module spliced while it was built");
        AssertContains(bullet, "each canonical URL once");
        AssertContains(bullet, "although it downloads nothing");
        AssertContains(bullet, "counts once per splice, never once per path");
    }

    /// <summary>
    /// No documented member — public or internal — restates a retired claim in the present tense.
    /// Historical narrative (past tense, dated) stays legal; the patterns target the claims X-34
    /// removed and the selector Q-09b deleted.
    /// </summary>
    [Fact]
    public void NoShippedDoc_RestatesARetiredClaim()
    {
        string[] forbidden =
        [
            // "The async twin always fails/stops/exhausts earlier" (Q-09a: it can also go deeper).
            @"\balways\b[^.;]{0,80}\b(earlier|shallower|sooner)\b",
            @"\b(earlier|shallower|sooner)\b[^.;]{0,40}\balways\b",
            // One portable safety factor / a depth limit calibrated against the host stack
            // (X-34). Frame-size calibration of the structural walks (parser, loader, AST
            // preflight) is a different, still-valid host-safety design and stays legal.
            @"\bmeasured margin\b",
            @"calibrat\w*[^.;]{0,60}\b(depth ceiling|depth limit|depth envelope|MaxSupportedDepth|MaxDepth)\b",
            @"\b(MaxSupportedDepth|MaxDepth|depth ceiling|depth limit|depth envelope)\b[^.;]{0,60}\bcalibrat",
            // A configured budget selecting another evaluator (Q-09b).
            @"\b(budgets?|limits?)\b[^.;]{0,80}\b(selects?|forces?|disables?|switch(es)? off)\b[^.;]{0,60}\b(generic|fusion|planning|optimi[sz])",
            @"can change which internal evaluation strategy runs",
        ];
        var violations = (
            from entry in Members.Value
            from pattern in forbidden
            let match = Regex.Match(entry.Value, pattern, RegexOptions.IgnoreCase | RegexOptions.CultureInvariant)
            where match.Success
            select $"{entry.Key}: `{match.Value}`").ToList();
        Assert.True(violations.Count == 0, "Retired claims in the shipped documentation:\n" + string.Join("\n", violations));
    }

    private static void AssertNoStackCalibration(string doc)
    {
        Assert.DoesNotMatch(new Regex(@"calibrat", RegexOptions.IgnoreCase), doc);
        // A fixed ratio such as `1.7x` or `2.6x`, or a measured boundary pair such as `222 / 333`.
        Assert.DoesNotMatch(new Regex(@"\b\d+(\.\d+)?x\b"), doc);
        Assert.DoesNotMatch(new Regex(@"\b\d{2,}\s*/\s*\d{2,}\b"), doc);
    }

    private static void AssertContains(string doc, string phrase)
        => Assert.True(
            doc.Contains(phrase, StringComparison.OrdinalIgnoreCase),
            $"Expected the documentation to state \"{phrase}\":\n{doc}");

    private static string Member(string name)
        => Members.Value.TryGetValue(name, out var doc)
            ? doc
            : throw new Xunit.Sdk.XunitException($"No documentation for {name} in the shipped KatLang.xml.");

    /// <summary>
    /// Plain text of the one list item in <paramref name="name"/>'s documentation whose bold lead-in is
    /// <paramref name="lead"/>, so that text elsewhere in the member cannot satisfy an assertion about that item.
    /// </summary>
    private static string Bullet(string name, string lead)
    {
        if (!MemberElements.Value.TryGetValue(name, out var member))
            throw new Xunit.Sdk.XunitException($"No documentation for {name} in the shipped KatLang.xml.");

        var items = member.Descendants("item")
            .Where(item => item.Element("b") is { } bold && string.Equals(bold.Value.Trim(), lead, StringComparison.OrdinalIgnoreCase))
            .ToList();
        return items.Count == 1
            ? Render(items[0])
            : throw new Xunit.Sdk.XunitException(
                $"Expected one \"{lead}\" item in the documentation of {name} in the shipped KatLang.xml, found {items.Count}.");
    }

    private static IReadOnlyDictionary<string, XElement> LoadMemberElements()
    {
        var path = Path.ChangeExtension(typeof(EvaluationLimits).Assembly.Location, ".xml");
        if (!File.Exists(path))
            throw new Xunit.Sdk.XunitException($"The KatLang XML documentation must ship beside the assembly: {path}");

        return XDocument.Load(path).Root!.Element("members")!.Elements("member")
            .ToDictionary(member => (string)member.Attribute("name")!, StringComparer.Ordinal);
    }

    /// <summary>Plain text of one member's documentation, or of one element of it: a cross-reference renders as its simple name.</summary>
    private static string Render(XElement member)
    {
        var text = new StringBuilder();
        Append(member, text);
        return Regex.Replace(text.ToString(), @"\s+", " ").Trim();

        static void Append(XElement element, StringBuilder text)
        {
            foreach (var node in element.Nodes())
            {
                switch (node)
                {
                    case XText literal:
                        text.Append(literal.Value);
                        break;
                    case XElement { Name.LocalName: "see" or "seealso" } reference when reference.Value.Length > 0:
                        text.Append(reference.Value);
                        break;
                    case XElement { Name.LocalName: "see" or "seealso" } reference:
                        text.Append(SimpleName((string?)reference.Attribute("cref") ?? (string?)reference.Attribute("langword") ?? ""));
                        break;
                    case XElement { Name.LocalName: "paramref" or "typeparamref" } reference:
                        text.Append((string?)reference.Attribute("name"));
                        break;
                    case XElement child:
                        text.Append(' ');
                        Append(child, text);
                        text.Append(' ');
                        break;
                }
            }
        }
    }

    private static string SimpleName(string cref)
    {
        var name = cref.IndexOf(':') is var colon and >= 0 ? cref[(colon + 1)..] : cref;
        if (name.IndexOf('(') is var parenthesis and >= 0)
            name = name[..parenthesis];
        return name[(name.LastIndexOf('.') + 1)..];
    }
}
