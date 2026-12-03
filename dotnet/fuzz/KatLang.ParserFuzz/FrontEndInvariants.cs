using KatLang;

namespace KatLang.ParserFuzz;

/// <summary>The stage of the frontend pipeline the harness was executing.</summary>
internal enum FrontEndPhase
{
    RawParse,
    RawInvariants,
    FrontendProcess,
    FrontendTraversal,
    DiagnosticPrefix,
    Determinism,
    WrapperParity,
    ModuleProcess,
    DeferredSelection,
}

/// <summary>Thrown when a frontend invariant is violated. Escapes the fuzz callback as a
/// recorded crash; the phase is recovered separately by the replay driver.</summary>
internal sealed class FrontEndInvariantException(string message) : Exception(message);

/// <summary>
/// Coverage-guided invariants for the default elaborated frontend
/// (<see cref="FrontEndPipeline.Process(string)"/>, the no-download overload). Every
/// unexpected managed exception escapes so the fuzzing engine records it as a crash.
///
/// Stages:
///   1. raw parse (reference)      — <c>Parser.ParseSyntax</c>
///   2. raw invariants             — existing raw-parser invariants + raw AST spans
///   3. frontend process           — <c>FrontEndPipeline.Process</c> (no downloader)
///   4. frontend traversal         — total, cycle-safe walk + spans + no SequenceConstruct
///                                   + DotCall phase contract + capture owner depths
///   5. diagnostic-prefix          — raw diagnostics are an unchanged prefix of frontend's
///   6. determinism                — same source ⇒ identical structural fingerprint
///   7. public-wrapper parity      — Parser.Parse == Process().ToParseResult() (sampled)
///   8. module process             — only when stage 3 kept a load: the async front end over the
///                                   in-memory modules, its provisional tree, nothing selected
///   9. deferred selection         — selected and untaken branches, each published body, the
///                                   whole tree again (<see cref="FrontEndModuleStage"/>)
///
/// CAPTURE OWNER DEPTHS (<see cref="CheckCaptureOwnerDepths"/>). Every tree a stage publishes —
/// the frontend result, its repetitions in stage 6 and the public wrapper's root in stage 7,
/// each with whatever diagnostics recovery reported beside it, and in stages 8 and 9 the tree
/// with deferred branches before any selection, every body a selection publishes and the tree
/// after the selections — is checked: no declaration may publish a capture requirement at a
/// negative owner depth. The check reads the published metadata only; it adds nothing to
/// <see cref="FrontEndFingerprint"/>, whose text is unchanged.
///
/// The frontend passes (load guard, parameter detection, implicit-argument resolution,
/// property exposure, clause-family classification) are exercised through the real
/// pipeline; none of them is reimplemented here.
/// </summary>
internal static class FrontEndInvariants
{
    // Sampling for the expensive extra-parse checks (deterministic per input). Documented
    // in dotnet/fuzz/README.md.
    private const uint WrapperParitySampleModulus = 8;        // ~1 in 8 inputs
    private const uint InputIndependenceSampleModulus = 32;   // ~1 in 32 inputs

    // A fixed, unrelated program processed *between* two runs of the same source to detect
    // leaked static / cross-parse frontend state. Uses deconstruction (synthetic shared-
    // source properties) + an implicit parameter to stress the most stateful passes.
    private const string ProbeSourceB = "p, q, r = (1, 2, 3)\nHelper(x) = x + p\nHelper(q) + r";

    /// <summary>Fuzz-callback entry: runs all stages and lets any violation escape.</summary>
    public static void Check(string source)
    {
        var phase = FrontEndPhase.RawParse;
        Run(source, ref phase);
    }

    /// <summary>Runs the stages, advancing <paramref name="phase"/> to the stage in
    /// progress before each one so a thrown exception leaves it pointing at the culprit.</summary>
    public static FrontEndResult Run(string source, ref FrontEndPhase phase)
        => Run(source, ref phase, out _);

    /// <summary><see cref="Run(string, ref FrontEndPhase)"/>, with what stages 8 and 9 observed:
    /// <c>null</c> when the source holds no <c>load</c> directive and they had nothing to do.</summary>
    public static FrontEndResult Run(string source, ref FrontEndPhase phase, out FrontEndModuleReport? modules,
        Action<int, DeferredModuleRegion, EvalResult<Algorithm>>? recordSelection = null)
    {
        var lineWidths = SourceSpanValidator.LineWidths(source);

        phase = FrontEndPhase.RawParse;
        var syntax = Parser.ParseSyntax(source);

        phase = FrontEndPhase.RawInvariants;
        FuzzInvariants.Check(source, syntax);
        new AstSpanWalker(lineWidths, "raw").VisitAlgorithm(syntax.Root);

        phase = FrontEndPhase.FrontendProcess;
        var frontend = FrontEndPipeline.Process(source);

        phase = FrontEndPhase.FrontendTraversal;
        new AstSpanWalker(lineWidths, "frontend").VisitAlgorithm(frontend.ElaboratedRoot);
        CheckDiagnosticSpans(frontend.Diagnostics, lineWidths);
        var violation = DotCallElaborationInvariant.CheckElaborated(frontend.ElaboratedRoot);
        if (violation is not null)
            throw new FrontEndInvariantException(
                $"Frontend tree violated the DotCall phase contract: {violation.Description}");
        CheckCaptureOwnerDepths(frontend.ElaboratedRoot, "frontend");

        phase = FrontEndPhase.DiagnosticPrefix;
        CheckDiagnosticPrefix(syntax.Diagnostics, frontend.Diagnostics);

        phase = FrontEndPhase.Determinism;
        var fp1 = FrontEndFingerprint.Compute(frontend.ElaboratedRoot, frontend.Diagnostics, frontend.HasDeferredModuleRegions);
        var frontendAgain = FrontEndPipeline.Process(source);
        // The fingerprint holds no capture position, so each repetition's own tree is checked.
        CheckCaptureOwnerDepths(frontendAgain.ElaboratedRoot, "repeated frontend");
        var fp2 = FrontEndFingerprint.Compute(frontendAgain.ElaboratedRoot, frontendAgain.Diagnostics, frontendAgain.HasDeferredModuleRegions);
        if (!string.Equals(fp1, fp2, StringComparison.Ordinal))
            throw new FrontEndInvariantException("Non-deterministic frontend result across two Process() calls on the same source.");

        // Input independence (sampled): A, B, A — an unrelated program between two runs of
        // the same source must not change the source's result (leaked static state).
        if (StableHash(source) % InputIndependenceSampleModulus == 0)
        {
            var probe = FrontEndPipeline.Process(ProbeSourceB);
            CheckCaptureOwnerDepths(probe.ElaboratedRoot, "input-independence probe");
            var frontendAfterB = FrontEndPipeline.Process(source);
            CheckCaptureOwnerDepths(frontendAfterB.ElaboratedRoot, "frontend after an unrelated source");
            var fp3 = FrontEndFingerprint.Compute(frontendAfterB.ElaboratedRoot, frontendAfterB.Diagnostics, frontendAfterB.HasDeferredModuleRegions);
            if (!string.Equals(fp1, fp3, StringComparison.Ordinal))
                throw new FrontEndInvariantException("Frontend result for a source changed after processing an unrelated source (leaked cross-parse state).");
        }

        phase = FrontEndPhase.WrapperParity;
        if (StableHash(source) % WrapperParitySampleModulus == 0)
        {
            var wrapper = Parser.Parse(source);
            CheckCaptureOwnerDepths(wrapper.Root, "Parser.Parse");
            var wrapperFp = FrontEndFingerprint.ComputeParseResult(wrapper.Root, wrapper.Diagnostics);
            var frontendParseFp = FrontEndFingerprint.ComputeParseResult(frontend.ElaboratedRoot, frontend.Diagnostics);
            if (!string.Equals(wrapperFp, frontendParseFp, StringComparison.Ordinal))
                throw new FrontEndInvariantException("Parser.Parse(source) differs from FrontEndPipeline.Process(source).ToParseResult().");
        }

        // Stages 8 and 9 advance the phase themselves, and only for a source that loads.
        modules = FrontEndModuleStage.Run(source, frontend, ref phase, recordSelection);
        return frontend;
    }

    /// <summary>
    /// CAPTURE OWNER DEPTHS. A capture requirement names its owner by position: the number of runtime
    /// scope levels from the property's declaring scope outward, 0 for the declaring owner itself and
    /// 1 or more for an enclosing one. A NEGATIVE depth names no level. It is what the exposure
    /// resolver's owner lookup answers for an owner on no level of the declaring chain
    /// (<c>SummaryScope.OwnerDepth</c>), so a published one is a capture with no reachable owning
    /// activation: the evaluator refuses the member wherever it is read, and owner decision Q1
    /// (2026-11-14) retired every such entry. This throws on the first one in <paramref name="root"/>.
    ///
    /// <para>Every declaration is passed once, through <see cref="PublishedRequirementWalker"/>:
    /// those written inside output rows, call arguments and captures included, on a recovery tree
    /// exactly as on a clean one. A declaration that publishes no capture positions (an exported
    /// property, a raw or host-built tree) has nothing to check, and every non-negative depth
    /// passes: which owner a position selects is the resolver's decision and is not judged here.
    /// A depth past the outermost level of the declaring chain, or one that lands on a level
    /// binding no such name, passes as well: which level binds the name is exposure semantics,
    /// pinned by the exposure tests and the census, not by this invariant.</para>
    ///
    /// <para>For a deferred branch, the eager tree includes the family's provisional contribution
    /// in its published captures. Walk the placeholder as stored. If a selection has already
    /// published a body, enqueue that body so nested deferral adds no stack depth. Reading
    /// metadata never materializes a region.</para>
    /// </summary>
    /// <returns>The number of capture requirements read: what a caller compares to know a tree's
    /// metadata was reached.</returns>
    internal static int CheckCaptureOwnerDepths(Algorithm root, string which)
        => WalkCaptureOwnerDepths(root, which).CapturesRead;

    /// <summary>
    /// <see cref="CheckCaptureOwnerDepths"/>, returning what the walk met besides captures: the
    /// deferred region of every placeholder it passed, once per region, in walk order (a published
    /// body's own regions after the tree holding it), and how many of those regions had published
    /// a body, which the walk then read. Stages 8 and 9 select branches from this list.
    /// </summary>
    internal static CaptureOwnerDepthWalk WalkCaptureOwnerDepths(Algorithm root, string which)
    {
        var walker = new CaptureOwnerDepthWalker(which);
        walker.VisitAlgorithm(root);
        while (walker.TryTakeMaterializedBody(out var body))
            walker.VisitAlgorithm(body);
        return new CaptureOwnerDepthWalk(walker.CapturesRead, walker.Regions, walker.MaterializedBodies);
    }

    private sealed class CaptureOwnerDepthWalker(string which) : PublishedRequirementWalker
    {
        private const int MaxReportedCaptures = 16;
        private readonly Queue<Algorithm> _materializedBodies = new();
        private readonly HashSet<DeferredModuleRegion> _regions = new(ReferenceEqualityComparer.Instance);

        public int CapturesRead { get; private set; }

        public List<DeferredModuleRegion> Regions { get; } = [];

        public int MaterializedBodies { get; private set; }

        public bool TryTakeMaterializedBody([System.Diagnostics.CodeAnalysis.NotNullWhen(true)] out Algorithm? body)
            => _materializedBodies.TryDequeue(out body);

        // Views of one branch occurrence share its region, and with it one published body.
        protected override void VisitFirst(Algorithm algorithm)
        {
            if (algorithm.DeferredRegion is not { } region || !_regions.Add(region))
                return;
            Regions.Add(region);
            if (region.TryGetMaterialized(out var materialized))
            {
                MaterializedBodies++;
                _materializedBodies.Enqueue(materialized);
            }
        }

        protected override void VisitRequirements(Property property)
        {
            if (property.CaptureRequirements is not { } captures)
                return;

            CapturesRead += captures.Count;
            foreach (var capture in captures)
            {
                if (capture.OwnerDepth >= 0)
                    continue;
                var declared = property.FirstDeclarationSpan is { } span
                    ? $" declared at {SourceSpanValidator.Describe(span)}"
                    : " (no written declaration)";
                var published = string.Join(", ", captures.Take(MaxReportedCaptures).Select(c => $"{c.Name}@{c.OwnerDepth}"));
                if (captures.Count > MaxReportedCaptures)
                    published += $", ... ({captures.Count} in all)";
                throw new FrontEndInvariantException(
                    $"{which} tree publishes a capture requirement with no reachable owner: property '{property.Name}'{declared} " +
                    $"requires '{capture.Name}' at owner depth {capture.OwnerDepth} (published captures: {published}).");
            }
        }
    }

    private static void CheckDiagnosticSpans(IReadOnlyList<Diagnostic> diagnostics, int[] lineWidths)
    {
        foreach (var d in diagnostics)
        {
            if (d.Span is not { } span) continue;   // unpositioned diagnostics carry no coordinate to check
            var reason = SourceSpanValidator.Validate(span, lineWidths);
            if (reason is not null)
                throw new FrontEndInvariantException(
                    $"Invalid frontend diagnostic span [{reason}]: span={SourceSpanValidator.Describe(d.Span)} message='{d.Message}'");
        }
    }

    private static void CheckDiagnosticPrefix(IReadOnlyList<Diagnostic> syntax, IReadOnlyList<Diagnostic> frontend)
    {
        if (frontend.Count < syntax.Count)
            throw new FrontEndInvariantException(
                $"Frontend dropped raw diagnostics: raw has {syntax.Count}, frontend has {frontend.Count}.");

        for (int i = 0; i < syntax.Count; i++)
        {
            var a = syntax[i];
            var b = frontend[i];
            if (a.Severity != b.Severity
                || !string.Equals(a.Message, b.Message, StringComparison.Ordinal)
                || !SpanEquals(a.Span, b.Span))
            {
                throw new FrontEndInvariantException(
                    $"Raw syntax diagnostic #{i} not preserved as a frontend prefix: " +
                    $"raw=[{a.Severity}|{a.Message}|{SourceSpanValidator.Describe(a.Span)}] " +
                    $"frontend=[{b.Severity}|{b.Message}|{SourceSpanValidator.Describe(b.Span)}]");
            }
        }
    }

    // Spans are values: lifted equality compares coordinates, and two absent spans are equal.
    private static bool SpanEquals(SourceSpan? a, SourceSpan? b) => a == b;

    /// <summary>FNV-1a over UTF-16 code units — stable across processes (unlike
    /// <c>string.GetHashCode</c>) so sampling decisions are reproducible.</summary>
    private static uint StableHash(string s)
    {
        uint h = 2166136261;
        foreach (char c in s) { h ^= c; h *= 16777619; }
        return h;
    }

    /// <summary>
    /// Total, cycle-safe walk of an AST that validates every non-null source-backed span
    /// (expression, member, and declaration spans) and forbids
    /// <see cref="Expr.SequenceConstruct"/>. Reuses <see cref="AstWalker"/>, which visits
    /// children only and never follows the parent/back-reference field.
    /// </summary>
    private sealed class AstSpanWalker(int[] lineWidths, string which) : AstWalker
    {
        public override void VisitExpr(Expr expr)
        {
            if (expr is Expr.SequenceConstruct)
                throw new FrontEndInvariantException(
                    $"{which} AST contains Expr.SequenceConstruct — an internal-only node with no legal origin.");
            Check(expr.Span, "expression");
            base.VisitExpr(expr);
        }

        protected override void VisitPropertyDeclaration(Property property, SourceSpan span) => Check(span, "property-declaration");
        protected override void VisitExplicitParameterDeclaration(Algorithm algorithm, ParameterDeclaration declaration) => Check(declaration.Span, "parameter-declaration");
        protected override void VisitConditionalBinderDeclaration(Pattern.Bind pattern, SourceSpan span) => Check(span, "conditional-binder");
        protected override void VisitCollectMarker(SourceSpan span) => Check(span, "collect-marker");
        protected override void VisitDotMemberIdentifier(Expr.DotCall expr, SourceSpan span) => Check(span, "dot-member");

        private void Check(SourceSpan? span, string kind)
        {
            if (span is not { } written) return;   // synthetic / spanless nodes are allowed
            var reason = SourceSpanValidator.Validate(written, lineWidths);
            if (reason is not null)
                throw new FrontEndInvariantException(
                    $"Invalid {which} {kind} span [{reason}]: span={SourceSpanValidator.Describe(span)}");
        }
    }
}

/// <summary>One walk of <see cref="FrontEndInvariants.WalkCaptureOwnerDepths"/>: the capture requirements
/// it read, the deferred regions it met (each once, in walk order) and how many of them had published
/// a body the walk read.</summary>
internal readonly record struct CaptureOwnerDepthWalk(
    int CapturesRead, IReadOnlyList<DeferredModuleRegion> Regions, int MaterializedBodies);

/// <summary>
/// THE ONE harness walk of the requirement metadata a tree publishes
/// (<see cref="Property.RequiredAncestorParameters"/>, <c>Property.CaptureRequirements</c>): the capture
/// owner-depth invariant (<see cref="FrontEndInvariants.CheckCaptureOwnerDepths"/>) and the requirement
/// fingerprint of the semantic differential (<see cref="FrontEndMemoryProbe.RequirementFingerprint"/>) read
/// every declaration through it, so neither can pass over an owner the other sees.
///
/// <para>It walks all stored semantic children, including the algorithms written in output rows, call
/// arguments and captures (a properties-only recursion skips those owners' annotations). Elaborated
/// trees share nodes, so each algorithm, expression and argument bundle is expanded once per walker, by
/// identity; explicit parameter declarations carry no requirement and are not visited, which keeps a
/// wide deconstruction linear.</para>
/// </summary>
internal abstract class PublishedRequirementWalker : AstWalker
{
    private readonly HashSet<object> _seen = new(ReferenceEqualityComparer.Instance);
    protected override bool VisitsExplicitParameterDeclarations => false;

    public override void VisitAlgorithm(Algorithm algorithm)
    {
        if (!_seen.Add(algorithm)) return;
        VisitFirst(algorithm);
        base.VisitAlgorithm(algorithm);
    }

    public override void VisitExpr(Expr expression)
    {
        if (!_seen.Add(expression)) return;
        base.VisitExpr(expression);
    }

    private protected override void VisitCallArguments(OutputBundle arguments)
    {
        if (_seen.Add(arguments)) base.VisitCallArguments(arguments);
    }

    protected sealed override void VisitProperty(Property property)
    {
        VisitRequirements(property);
        base.VisitProperty(property);
    }

    /// <summary>An algorithm the walk reaches for the first time, before its contents.</summary>
    protected virtual void VisitFirst(Algorithm algorithm)
    {
    }

    /// <summary>One declaration's published requirement metadata, before its value is walked.</summary>
    protected abstract void VisitRequirements(Property property);
}
