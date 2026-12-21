using System.Runtime.CompilerServices;

namespace KatLang;

/// <summary>
/// Explicit KatLang front-end boundary.
/// Starts from raw syntax and produces an elaborated program ready for
/// evaluator-facing and semantic-model consumers.
/// </summary>
internal static class FrontEndPipeline
{
    internal static FrontEndResult Process(string source)
    {
        var budget = new SourceProcessingBudget(null);
        if (TryRejectMainSource(source, budget, out var rejected))
            return rejected;

        return ProcessWithoutModuleElaboration(
            ElaborationInput.Parse(source, budget.CreateDiagnosticBag()), hostOperations: null, budget.Limits, traversalObservations: null,
            CancellationToken.None);
    }

    /// <summary>
    /// Synchronous options-configured front end. Module elaboration is ASYNC-ONLY
    /// (obtaining source text for <c>load</c> awaits <see cref="RunOptions.DownloadCode"/>),
    /// so a downloader-configured options object is rejected here before any parsing —
    /// there is no synchronous module-fetching pipeline to fall back to, and no blocking
    /// bridge is ever taken. Downloader-less options keep full synchronous processing:
    /// parsing and every elaboration pass are CPU work, and <c>load</c> syntax without a
    /// downloader keeps its established unavailability diagnostic.
    /// </summary>
    /// <exception cref="InvalidOperationException">
    /// <see cref="RunOptions.DownloadCode"/> is configured; use the asynchronous pipeline
    /// (<see cref="ProcessAsync(string, RunOptions?)"/> via <see cref="KatLangEngine.RunAsync"/> or
    /// <see cref="Parser.ParseAsync"/>).
    /// </exception>
    internal static FrontEndResult Process(string source, RunOptions? options)
        => Process(source, options, comparisonObservations: null, options?.TraversalObservations);

    /// <summary>
    /// <see cref="Process(string, RunOptions?)"/> with a passive clause-family duplicate-detection
    /// observer (null in production; see <see cref="PatternComparisonObservations"/>). Test entry.
    /// </summary>
    internal static FrontEndResult Process(string source, RunOptions? options, PatternComparisonObservations? comparisonObservations,
        FrontEndTraversalObservations? traversalObservations = null)
    {
        // Validation only: no loader exists on the synchronous path, but a nonsensical
        // allow-list fails loudly at every options boundary, not just the loading one.
        _ = NormalizeHostAdmission(options?.HostAdmission);
        ThrowIfSynchronousEntryWithDownloader(options);

        var cancellationToken = options?.SourceProcessingCancellationToken ?? CancellationToken.None;
        cancellationToken.ThrowIfCancellationRequested();

        var budget = new SourceProcessingBudget(options?.SourceProcessingLimits);
        if (TryRejectMainSource(source, budget, out var rejected))
            return rejected;

        // The operation's ONE bounded diagnostic list: the parse opens it and every later
        // stage reports into it (see DiagnosticBag). The parse observes the configured token
        // inside clause-family duplicate detection (SEC-03).
        var input = ElaborationInput.Parse(source, budget.CreateDiagnosticBag(), comparisonObservations, cancellationToken);
        cancellationToken.ThrowIfCancellationRequested();

        return ProcessWithoutModuleElaboration(input, options?.HostOperations, budget.Limits, traversalObservations, cancellationToken);
    }

    /// <summary>
    /// Asynchronous options-configured front end — the canonical path when
    /// <see cref="RunOptions.DownloadCode"/> is configured. Parsing, parameter detection,
    /// implicit-argument resolution, and exposure resolution remain synchronous CPU work;
    /// only module acquisition awaits, inside <see cref="ModuleLoader.ElaborateAsync"/>.
    /// With no downloader configured (or a downloader whose ValueTasks complete
    /// synchronously) the returned task completes synchronously on the calling thread —
    /// no work is scheduled elsewhere and nothing yields artificially.
    /// </summary>
    internal static ValueTask<FrontEndResult> ProcessAsync(string source, RunOptions? options)
        => ProcessAsync(source, options, comparisonObservations: null, options?.TraversalObservations);

    /// <summary>
    /// <see cref="ProcessAsync(string, RunOptions?)"/> with a passive clause-family
    /// duplicate-detection observer shared by the main parse and every module parse (null in
    /// production; see <see cref="PatternComparisonObservations"/>). Test entry.
    /// </summary>
    internal static async ValueTask<FrontEndResult> ProcessAsync(
        string source,
        RunOptions? options,
        PatternComparisonObservations? comparisonObservations,
        FrontEndTraversalObservations? traversalObservations = null)
    {
        // MIRROR OF Process(string, RunOptions?, PatternComparisonObservations?, FrontEndTraversalObservations?) — keep in lock-step; only module
        // elaboration is awaited.
        var allowedHosts = NormalizeHostAdmission(options?.HostAdmission);

        var cancellationToken = options?.SourceProcessingCancellationToken ?? CancellationToken.None;
        cancellationToken.ThrowIfCancellationRequested();

        var budget = new SourceProcessingBudget(options?.SourceProcessingLimits);
        if (TryRejectMainSource(source, budget, out var rejected))
            return rejected;

        // The operation's ONE bounded diagnostic list: the parse, the module loader (every
        // module and nested module), and every elaboration pass report into it. The parse
        // observes the configured token inside clause-family duplicate detection (SEC-03).
        var input = ElaborationInput.Parse(source, budget.CreateDiagnosticBag(), comparisonObservations, cancellationToken);
        cancellationToken.ThrowIfCancellationRequested();

        if (options?.DownloadCode is not null)
            return await ProcessWithModuleElaborationAsync(
                input,
                options.DownloadCode,
                allowedHosts,
                budget,
                options.HostOperations,
                comparisonObservations,
                traversalObservations,
                cancellationToken).ConfigureAwait(false);

        return ProcessWithoutModuleElaboration(input, options?.HostOperations, budget.Limits, traversalObservations, cancellationToken);
    }

    /// <summary>
    /// The one enforcement point for the async-only source-loading contract on
    /// synchronous entry paths (<see cref="KatLangEngine.Run"/>,
    /// <see cref="Parser.Parse(string, RunOptions?)"/>): module downloading awaits, so a
    /// synchronous entry cannot honor a downloader-configured options object and fails
    /// fast instead of blocking a thread or silently ignoring the configuration.
    /// </summary>
    private static void ThrowIfSynchronousEntryWithDownloader(RunOptions? options)
    {
        if (options?.DownloadCode is not null)
        {
            throw new InvalidOperationException(
                "RunOptions.DownloadCode is configured, but module loading is asynchronous; use " +
                "KatLangEngine.RunAsync (or an async convenience entry point) or Parser.ParseAsync, " +
                "or omit the downloader for source without load directives.");
        }
    }

    /// <summary>
    /// The options boundary of BOTH host-admission settings, on the synchronous and the
    /// asynchronous front end: the entries of <see cref="RunOptions.AllowedHosts"/> are validated
    /// and trimmed (<see cref="NormalizeAllowedHosts"/>), and <see cref="RunOptions.AllowAnyHost"/>
    /// is refused together with a list. A list restricts hosts and the option lifts the
    /// restriction, so neither could be honored without silently dropping the other. An init
    /// accessor sees one property at a time, so the pair is judged here, where a parse or run
    /// begins, and the order in which the two properties are initialized never matters.
    /// </summary>
    /// <exception cref="ArgumentException">
    /// An allowed-host entry is null, empty, or whitespace-only, or
    /// <see cref="RunOptions.AllowAnyHost"/> is set together with <see cref="RunOptions.AllowedHosts"/>.
    /// </exception>
    internal static ModuleLoadTarget.ModuleHostAdmission NormalizeHostAdmission(ModuleLoadTarget.ModuleHostAdmission? admission)
    {
        var allowedHosts = NormalizeAllowedHosts(admission?.AllowedHosts);
        if (admission is not { AllowAnyHost: true })
            return new ModuleLoadTarget.ModuleHostAdmission(allowedHosts, AllowAnyHost: false);

        if (allowedHosts is not null)
        {
            throw new ArgumentException(
                "RunOptions.AllowAnyHost is set together with RunOptions.AllowedHosts; " +
                "a run either admits every host or has a list of allowed hosts, never both.",
                nameof(RunOptions.AllowAnyHost));
        }

        return new ModuleLoadTarget.ModuleHostAdmission(AllowedHosts: null, AllowAnyHost: true);
    }

    /// <summary>
    /// Validates and normalizes <see cref="RunOptions.AllowedHosts"/> at the options boundary —
    /// the synchronous AND the asynchronous front end, so a nonsensical allow-list fails loudly
    /// wherever it is supplied, matching the <see cref="EvaluationLimits"/> /
    /// <see cref="SourceProcessingLimits"/> convention. A null set keeps the loader's default;
    /// every entry is trimmed; a null, empty, or whitespace-only entry is rejected with
    /// <see cref="ArgumentException"/> BEFORE any parsing or loader exists, because an empty
    /// entry under the exact-or-subdomain rule once collapsed into the suffix <c>"."</c> and
    /// admitted every root-anchored host name (bug-hunt B5a; the canonical allow-list itself —
    /// <see cref="ModuleLoadTarget.AllowedHosts"/> — refuses blank entries as well, so an
    /// internally constructed loader can never fail open either). The exact-or-subdomain rule
    /// itself (<see cref="ModuleLoadTarget"/>): <c>sub.ex.com</c> is admitted under
    /// <c>ex.com</c>, <c>ex.com.evil.net</c> is not, and both sides compare in canonical IDNA form.
    /// </summary>
    /// <exception cref="ArgumentException">An entry is null, empty, or whitespace-only.</exception>
    internal static IReadOnlyList<string>? NormalizeAllowedHosts(IEnumerable<string>? allowedHosts)
    {
        if (allowedHosts is null)
            return null;

        var normalized = new List<string>();
        var index = 0;
        foreach (var entry in allowedHosts)
        {
            if (string.IsNullOrWhiteSpace(entry))
            {
                throw new ArgumentException(
                    $"RunOptions.AllowedHosts entry {index} is {(entry is null ? "null" : "blank")}; " +
                    "every allowed host must be a non-blank host name.",
                    nameof(RunOptions.AllowedHosts));
            }

            normalized.Add(entry.Trim());
            index++;
        }

        return normalized;
    }

    /// <summary>
    /// Enforces the configured per-source length ceiling on the MAIN program before parsing and
    /// reserves it against the run-wide aggregate. A rejected source produces one structured
    /// <see cref="SourceProcessingDiagnostics.SourceLengthExceeded"/> diagnostic and no parse.
    /// </summary>
    private static bool TryRejectMainSource(string source, SourceProcessingBudget budget, out FrontEndResult rejected)
    {
        if (!budget.SourceLengthWithinLimit(source.Length))
        {
            rejected = new FrontEndResult(
                new Algorithm.User(null, [], [], [], []),
                [SourceProcessingDiagnostics.SourceLengthExceeded(source.Length, budget.MaxSourceLength)]);
            return true;
        }

        // Reserve the main program against the run-wide aggregate before any module is loaded, so
        // modules are charged on top of it. By default the per-source ceiling never exceeds the
        // aggregate ceiling, so this fits; a caller that configured the aggregate below its own
        // program source is rejected here rather than silently proceeding.
        if (!budget.TryReserveAggregate(source.Length))
        {
            rejected = new FrontEndResult(
                new Algorithm.User(null, [], [], [], []),
                [SourceProcessingDiagnostics.AggregateSourceLengthExceededByProgram(source.Length, budget.MaxAggregateSourceLength)]);
            return true;
        }

        rejected = null!;
        return false;
    }

    /// <summary>
    /// The front end without module elaboration. Every <c>load</c> directive is then
    /// UNAVAILABLE: it is reported once per site (<see cref="DiagnosticCode.LoadElaborationUnavailable"/>,
    /// which blocks evaluation), kept in place, and the program around it is elaborated
    /// PROVISIONALLY (see <see cref="FinalizeElaboration"/>), so the published root is an
    /// elaborated tree whatever the configuration.
    /// </summary>
    private static FrontEndResult ProcessWithoutModuleElaboration(
        ElaborationInput input,
        HostOperations? hostOperations,
        SourceProcessingLimits sourceProcessingLimits,
        FrontEndTraversalObservations? traversalObservations,
        CancellationToken cancellationToken)
    {
        var modulesUnavailable = ReportUnavailableLoads(input);

        return FinalizeElaboration(
            input,
            hostOperations: hostOperations,
            provisional: modulesUnavailable,
            sourceProcessingLimits: sourceProcessingLimits,
            traversalObservations: traversalObservations,
            cancellationToken: cancellationToken);
    }

    private static bool ReportUnavailableLoads(ElaborationInput input)
        => LoadElaborationGuard.ReportUnavailable(input.Current, input.Diagnostics);

    private static async ValueTask<FrontEndResult> ProcessWithModuleElaborationAsync(
        ElaborationInput input,
        Func<string, CancellationToken, ValueTask<string>> downloadCode,
        ModuleLoadTarget.ModuleHostAdmission allowedHosts,
        SourceProcessingBudget budget,
        HostOperations? hostOperations,
        PatternComparisonObservations? comparisonObservations,
        FrontEndTraversalObservations? traversalObservations,
        CancellationToken cancellationToken)
    {
        var loader = new ModuleLoader(
            input.Diagnostics,
            downloadCode,
            allowedHosts.AllowedHosts,
            budget,
            cancellationToken)
        {
            // Snapshot the initial syntax pass, including errors the diagnostic limit dropped.
            // The same bag will receive loader errors that must not suppress sibling requests.
            RootHasSyntaxErrors = input.Diagnostics.HasReportedErrors,
            AdmitsAnyHost = allowedHosts.AllowAnyHost,
            ComparisonObservations = comparisonObservations,
            TraversalObservations = traversalObservations,
        };
        var written = input.Take();
        input.Put(await loader.ElaborateAsync(written).ConfigureAwait(false));
        cancellationToken.ThrowIfCancellationRequested();

        if (RejectOverDeepComposition(input) is { } rejected)
            return rejected;

        // The tree as written: the program keeps its written forms for the runs that select a deferred branch (WrittenRoot).
        if (loader.DeferredRegionCount > 0)
            input.WrittenRoot = written;

        var modulesMissing = ReportMissingModules(input, loader);

        return FinalizeElaboration(
            input,
            hostOperations: hostOperations,
            hasDeferredModuleRegions: loader.DeferredRegionCount > 0,
            provisional: modulesMissing,
            modules: loader.ModuleUnits.BeginOperation(),
            sourceProcessingLimits: budget.Limits,
            traversalObservations: traversalObservations,
            cancellationToken: cancellationToken);
    }

    /// <summary>
    /// Module elaboration splices independently parsed module trees (each already structurally
    /// checked by ParseSyntax) into the host tree, so the COMPOSED root can be deeper than any
    /// single parse. Re-check it at the raw-syntax cap before the recursive load-invariant walk;
    /// a rejected composition returns the same placeholder-root convention ParseSyntax uses, so
    /// no downstream consumer ever walks the unsafe tree. (FinalizeElaboration then applies the
    /// lower elaboration gate shared with the non-module path.)
    /// </summary>
    private static FrontEndResult? RejectOverDeepComposition(ElaborationInput input)
    {
        if (AstStructuralPreflight.Check(
                input.Current,
                AstStructuralPreflight.RawSyntaxMaxAstDepth,
                AstConsumerProfile.FullyRecursive) is not { } structuralRejection)
            return null;

        input.Diagnostics.Add(AstStructuralPreflight.ToParseDiagnostic(
            structuralRejection, AstStructuralPreflight.RawSyntaxMaxAstDepth));
        return new FrontEndResult(new Algorithm.User(null, [], [], [], []), input.Diagnostics);
    }

    /// <summary>
    /// An unresolved load directive left outside deferred regions means a module is MISSING:
    /// the loader refused it for a root syntax error or a problem at the site and kept it
    /// in place (ModuleLoader.RefuseLoad), or the traversal never reached it. Only the
    /// latter is an internal failure of module elaboration.
    /// Either way the tree is published as a PROVISIONAL elaboration (see FinalizeElaboration),
    /// exactly like a program parsed without a downloader, so no consumer of a parse result
    /// ever receives raw syntax or a tree that pretends a module was something it was not.
    /// </summary>
    private static bool ReportMissingModules(ElaborationInput input, ModuleLoader loader)
    {
        var root = input.Current;
        var modulesMissing = LoadElaborationGuard.TryFindFirstUnresolvedLoad(root, out _);
        if (modulesMissing && LoadElaborationGuard.TryFindFirstUnresolvedLoad(root, loader.RefusedLoads, out _))
            input.Diagnostics.Add(LoadElaborationGuard.CreatePostElaborationInvariantDiagnostic(root, loader.RefusedLoads));
        return modulesMissing;
    }

    /// <summary>
    /// The complete elaboration of a load-elaborated root: the structural gate, parameter
    /// detection (name resolution), implicit-argument resolution (automatic parameter forwarding),
    /// the declaration and open validators, and exposure resolution. Every parse result's root is produced here (or is
    /// the empty placeholder root of a rejected source), so a published root is ALWAYS an
    /// elaborated tree — never raw syntax.
    /// <para>
    /// A <paramref name="provisional"/> elaboration is the one for a program that still carries
    /// unresolved <c>load</c> directives outside deferred regions — a MISSING module: unavailable
    /// (the parse had no downloader) or refused by module elaboration (a root syntax error,
    /// a failed fetch, a refused target, a cycle, a budget limit, invalid module source) —
    /// and it is the whole-document
    /// instance of a deferred module region's eager provisional elaboration: the same passes
    /// build the same tree, the load directives stay in place as the source constructs they are,
    /// and the passes' diagnostics are WITHHELD, because any of them may depend on members the
    /// missing modules would have supplied (an undeclared name an <c>open</c> would provide, a
    /// root parameter inferred for it, an open path through a module, a refused forwarding to a
    /// module callable) and a module's reach is not confined to its load site: an <c>open</c>
    /// covers every nested scope and a dot path can navigate into a module property from
    /// anywhere. (A deferred materialization whose loads fail likewise runs no pass at all.) The
    /// operation's own diagnostics — load failures
    /// (<see cref="DiagnosticCode.LoadElaborationUnavailable"/>, <see cref="DiagnosticCode.LoadFetchFailed"/>,
    /// …), syntax errors, and the structural gate below — are reported as always and keep the
    /// result unevaluable, while editor tooling models the tree with module-dependent names
    /// indeterminate (<see cref="Semantics.IdentifierClassification.DeferredModuleReference"/>).
    /// </para>
    /// </summary>
    private static FrontEndResult FinalizeElaboration(
        ElaborationInput input,
        HostOperations? hostOperations = null,
        bool hasDeferredModuleRegions = false,
        bool provisional = false,
        ModuleUnits? modules = null,
        SourceProcessingLimits? sourceProcessingLimits = null,
        FrontEndTraversalObservations? traversalObservations = null,
        CancellationToken cancellationToken = default)
    {
        cancellationToken.ThrowIfCancellationRequested();

        // The elaboration passes below (parameter detection's rewriting walk,
        // implicit-argument and exposure resolution) recurse with evaluation-class
        // frame sizes — a ~500-626-node composed tree overflows a 1 MiB thread inside
        // ParameterDetector.RewriteParams — so trees between the raw-syntax cap and
        // the evaluation ceiling are rejected HERE, on both the module and non-module
        // paths, with one structured diagnostic instead of being walked at
        // machine-dependent risk. This is the pipeline's ONE elaboration gate, and it
        // judges two trees: the one elaboration receives (here) and the one it
        // publishes (again after implicit-argument resolution, CompleteBeforeExposure).
        // Elaboration itself adds depth in proportion to the input — formula lifting and
        // bare forwarding write calls whose argument rebuilds the callee's nested
        // parameter pattern, and output spreading inserts a spread per marked call — so
        // no margin absorbs it, and the published root that every consumer of a parse
        // result takes as gated (SemanticModelBuilder.Build) is judged like written source.
        if (RejectOverDeepElaboration(input, cancellationToken) is { } rejected)
            return rejected;

        var diagnostics = input.Diagnostics;

        // Every pass below reports into `passDiagnostics`: the operation's bag, or — for a
        // provisional elaboration — a bag of the same capacity that nothing ever commits (see
        // the summary). The passes themselves run identically either way, so the provisional
        // tree is exactly the tree the same program elaborates to without its modules.
        var passDiagnostics = provisional ? diagnostics.CreateStage() : diagnostics;

        modules ??= new ModuleUnits();
        passDiagnostics.ModuleOrigins = modules.Registry;
        try
        {
            if (CompleteBeforeExposure(input, passDiagnostics, hostOperations, modules, hasDeferredModuleRegions,
                    sourceProcessingLimits, traversalObservations, out var deferredOperation, cancellationToken) is { } refused)
                return refused;

            cancellationToken.ThrowIfCancellationRequested();
            ResolveExposure(input, hostOperations, modules, traversalObservations, cancellationToken);
            cancellationToken.ThrowIfCancellationRequested();

            // THE NEVER-PASSING READ (owner decision of 2026-12-09, Option B): a read that can never pass its owner's
            // access check where the evaluator makes it is refused here, before anything runs. It reads the
            // classification exposure resolution just published, and judges a tree the earlier passes accepted.
            if (!passDiagnostics.HasReportedErrors)
                ValidateNeverPassingReads(input, passDiagnostics, hostOperations, traversalObservations, cancellationToken);
            cancellationToken.ThrowIfCancellationRequested();

            // The program's later operations (deferred materializations) receive these module units —
            // the very declarations this tree holds — when this elaboration is the evaluable one.
            if (!provisional && !diagnostics.HasReportedErrors)
                modules.Publish(deferredOperation?.Freeze(cancellationToken));
        }
        catch (StaticQueryLimitExceededException error)
        {
            diagnostics.Add(StaticStructureAdmission.Rejection(error));
            return new(new Algorithm.User(null, [], [], [], []), diagnostics);
        }
        catch (FrontEndStackExhaustedException)
        {
            // A pass's per-level stack probe fired (FrontEndStack): the host thread cannot finish
            // elaborating a tree the gate above admitted. Like the static-query refusal, the
            // diagnostic goes to the operation's bag — never to passDiagnostics, which a
            // provisional elaboration never commits — with the established placeholder root.
            diagnostics.Add(SourceProcessingDiagnostics.ModuleElaborationStackExhausted(EvaluationLimits.MaxSupportedAstDepth));
            return new(new Algorithm.User(null, [], [], [], []), diagnostics);
        }
        finally
        {
            passDiagnostics.ModuleOrigins = null;
        }

        // B2c: a tree with deferred module regions is evaluated by the async evaluation
        // family only (materializing a selected branch awaits the module downloader). The
        // placeholders the tree carries are what route it there and what make the synchronous
        // entry points reject it (DeferredModuleRegion.RequiresAsyncEvaluation walks the tree
        // itself), so no root has to be marked — and no copy of one can lose a mark.
        return new FrontEndResult(ElaboratedUserRoot(input.Take()), diagnostics, hasDeferredModuleRegions);
    }

    /// <summary><see cref="CompleteBeforeExposure(ElaborationInput, DiagnosticBag, HostOperations?, ModuleUnits, bool, SourceProcessingLimits?, FrontEndTraversalObservations?, out StaticStructureOperation?, CancellationToken)"/> unobserved.</summary>
    internal static FrontEndResult? CompleteBeforeExposure(
        ElaborationInput input, DiagnosticBag passDiagnostics, HostOperations? hostOperations, ModuleUnits modules,
        bool hasDeferredModuleRegions, SourceProcessingLimits? sourceProcessingLimits,
        out StaticStructureOperation? deferredOperation, CancellationToken cancellationToken)
        => CompleteBeforeExposure(input, passDiagnostics, hostOperations, modules, hasDeferredModuleRegions, sourceProcessingLimits,
            observations: null, out deferredOperation, cancellationToken);

    // End the producer's frame before exposure. Clearing the operation local alone leaves the
    // admission call's return buffer (and its argument spills) live in Tier 0.
    [MethodImpl(MethodImplOptions.NoInlining)]
    internal static FrontEndResult? CompleteBeforeExposure(
        ElaborationInput input, DiagnosticBag passDiagnostics, HostOperations? hostOperations, ModuleUnits modules,
        bool hasDeferredModuleRegions, SourceProcessingLimits? sourceProcessingLimits,
        FrontEndTraversalObservations? observations,
        out StaticStructureOperation? deferredOperation, CancellationToken cancellationToken)
    {
        deferredOperation = null;

        // Host-operation names resolve during parameter detection (through the
        // configuration's extended semantic prelude), so referencing one never turns
        // it into an implicit parameter — the front-end half of the same name-level
        // agreement the built-in Math module relies on.
        // NAME RESOLUTION and AUTOMATIC PARAMETER FORWARDING are two separate operations
        // (Q-04, decided September 28 2026): detection decides what every written name
        // denotes, and implicit-argument resolution then forwards, to each referenced callee,
        // the parameter bindings those decisions established — adding a forwarded parameter
        // only where none exists. Forwarding never feeds back into name resolution: a
        // parameter it adds is never what a written name refers to, so no binding is
        // re-selected once signatures are complete (the former ownership-completion pass
        // re-selected them, which is how adding a reference could rebind a written name).
        // Every loaded module is ONE unit of the program (Q-31 H-P + Q-32 I-U): each pass elaborates
        // it once, rooted at the prelude, wherever it is spliced (see ModuleUnitRegistry).
        FrontEndTraversalObservations.PassBoundary(observations, FrontEndPassStage.Admit, begin: true);
        var operation = StaticStructureAdmission.Create(input.Current, hostOperations, sourceProcessingLimits, cancellationToken: cancellationToken).Operation;
        // A host's change of a declaration that a deferred branch holds is compared when a run selects the branch: the
        // program keeps the written forms of its eager part for that comparison (WrittenDeclarations.WrittenForms). Only a
        // tree that repeats a declaration can hold such a change; a parsed program keeps nothing.
        if (input.TakeWrittenRoot() is { } writtenRoot && hasDeferredModuleRegions
            && (operation.RepeatsDeclarations || operation.RepeatsDeferredDeclarations))
        {
            modules.StageWrittenForms(WrittenDeclarations.WrittenForms.Of(writtenRoot, input.Current, cancellationToken));
        }
        FrontEndTraversalObservations.PassBoundary(observations, FrontEndPassStage.Admit, begin: false);
        DetectParameters(input, hostOperations, passDiagnostics, modules, operation, observations);
        if (passDiagnostics.HasReported(DiagnosticCode.SelfDependentInferredParameters))
            return RecoverAfterSelfDependentInference(input, input.Diagnostics, passDiagnostics, operation, hasDeferredModuleRegions, cancellationToken);

        cancellationToken.ThrowIfCancellationRequested();

        // Implicit-argument resolution also REPORTS the forwarding it had to refuse: a
        // registry-proven value-demanding position whose referenced callable needs implicit
        // parameters the enclosing CLOSED explicit list cannot supply can never be satisfied
        // by any call of that algorithm, so it is a static well-formedness failure of the
        // closed interface — the same rule parameter detection applies to a directly written
        // undeclared identifier, one indirection further out.
        ResolveImplicitArguments(input, passDiagnostics, hostOperations, modules, operation, observations);
        // B3-5★: a refused signature selection (a recursive inference that does not settle, or an .Algorithm classification
        // without one grounded consistent reading) is the same family as A1, with the same recovery: the resolver
        // returned the detected tree unrewritten and unpublished.
        if (passDiagnostics.HasReported(DiagnosticCode.SelfDependentInferredParameters))
            return RecoverAfterSelfDependentInference(input, input.Diagnostics, passDiagnostics, operation, hasDeferredModuleRegions, cancellationToken);

        // THE ELABORATED TREE IS GATED TOO: resolution writes the calls of formula lifting and bare forwarding and the
        // spreads of output spreading, so the tree it returns can be deeper than the one the elaboration gate admitted.
        // The same gate judges it before any later pass walks it, with the written tree's refusal: AstDepthLimitExceeded
        // into the operation's bag (a provisional elaboration included) and the placeholder root, so a marked program is
        // refused exactly as its explicit-`*` counterpart is, and no consumer of the result meets a deeper tree.
        if (RejectOverDeepElaboration(input, cancellationToken) is { } overDeep)
            return overDeep;

        // The parameter/property collision rule, the open PROVIDER rule, and the output rule
        // need completed signatures (an inferred parameter list is final only now) and nothing
        // from exposure, so they run here: an algorithm with inferred parameters and no output is
        // this front end's error, never the evaluator's (X-07; a written list was reported at
        // parse time). They read completed structure, whose projections below served regions
        // (B3-5★) the static ledger charges, so its refusal is theirs as well.
        ValidateCompletedSignatures(input, passDiagnostics, hostOperations, operation, observations, cancellationToken);
        // Exposure runs after this frame released the operation: it receives only the operation's identity table.
        input.ExposureElaborations = operation.NewElaborations(ModuleUnitPass.Exposure);
        if (hasDeferredModuleRegions)
        {
            deferredOperation = operation;
            // The program's materializations identify their elaborations against the ones these passes gave an identity,
            // those of the provisional views included (MaterializedElaborations); the evaluable elaboration publishes the
            // table.
            if (operation.ProgramElaborations is { } programElaborations)
                modules.StageMaterializedElaborations(programElaborations);
        }
        return null;
    }

    // ── One frame per pass (SEC-S1) ────────────────────────────────────────────
    // Each helper takes its pass's input out of the hand-off and puts the output back, so the
    // input is referenced only from the helper's own frame and becomes unreachable when the pass
    // returns (apart from what the output shares with it). The pipeline methods above never hold
    // a tree in a local, a parameter, or an argument temporary: unoptimized (tier-0) code reports
    // those live for the whole method, which kept the raw syntax tree, the detected tree, and a
    // finished validator's memo alive through every later pass.

    /// <summary>
    /// THE ONE ELABORATION GATE (<see cref="EvaluationLimits.MaxSupportedAstDepth"/>, fully recursive profile), applied to
    /// the tree elaboration receives (decided by the raw gate's measurement while that tree is unchanged) and to every tree
    /// elaboration publishes: after implicit-argument resolution, and on the recovery after self-dependent inference. A
    /// refusal reports the structural diagnostic into the operation's bag — never a provisional stage, which nothing
    /// commits — and returns the established placeholder root, so no pass after the gate and no consumer of a parse result
    /// walks a tree beyond the ceiling.
    /// </summary>
    private static FrontEndResult? RejectOverDeepElaboration(ElaborationInput input, CancellationToken cancellationToken)
    {
        if (input.ConsumeRawGateMeasurement(EvaluationLimits.MaxSupportedAstDepth))
            return null;

        var rejection = AstStructuralPreflight.CheckSourceElaboration(input.Current, cancellationToken);
        cancellationToken.ThrowIfCancellationRequested();
        if (rejection is null)
            return null;

        input.Diagnostics.Add(AstStructuralPreflight.ToParseDiagnostic(
            rejection, EvaluationLimits.MaxSupportedAstDepth));
        return new FrontEndResult(new Algorithm.User(null, [], [], [], []), input.Diagnostics);
    }

    private static void DetectParameters(
        ElaborationInput input, HostOperations? hostOperations, DiagnosticBag passDiagnostics, ModuleUnits modules, StaticStructureOperation? operation,
        FrontEndTraversalObservations? observations)
    {
        FrontEndTraversalObservations.PassBoundary(observations, FrontEndPassStage.Detect, begin: true);
        var (parameterizedRoot, _) = ParameterDetector.DetectPrevalidated(
            input.Take(), hostOperations, observations, passDiagnostics, modules, operation);
        input.Put(parameterizedRoot);
        FrontEndTraversalObservations.PassBoundary(observations, FrontEndPassStage.Detect, begin: false);
    }

    private static void ResolveImplicitArguments(
        ElaborationInput input, DiagnosticBag passDiagnostics, HostOperations? hostOperations, ModuleUnits modules, StaticStructureOperation? operation,
        FrontEndTraversalObservations? observations)
    {
        FrontEndTraversalObservations.PassBoundary(observations, FrontEndPassStage.Resolve, begin: true);
        input.Put(ImplicitArgumentResolver.ResolvePrevalidated(
            input.Take(), observations, passDiagnostics, hostOperations, modules, operation));
        FrontEndTraversalObservations.PassBoundary(observations, FrontEndPassStage.Resolve, begin: false);
    }

    // One frame per validator as well, so one validator's memo is gone before the next runs.
    // Each validator observes the source-processing token once per algorithm it expands (2.06).
    private static void ValidateCompletedSignatures(
        ElaborationInput input, DiagnosticBag passDiagnostics, HostOperations? hostOperations, StaticStructureOperation? operation,
        FrontEndTraversalObservations? observations, CancellationToken cancellationToken)
    {
        ValidateParameterPropertyCollisions(input, passDiagnostics, observations, cancellationToken);
        // Passes rewrite the open lists they were given and never introduce one, so an admitted graph with no open has no
        // provider question, and the presence walk over every node of the final tree would only repeat that answer.
        if (operation is not { AdmittedWithoutOpens: true })
            ValidateOpenProviders(input, passDiagnostics, hostOperations, observations, cancellationToken);
        ValidateInferredParameterOutputs(input, passDiagnostics, observations, cancellationToken);
    }

    private static void ValidateParameterPropertyCollisions(ElaborationInput input, DiagnosticBag passDiagnostics,
        FrontEndTraversalObservations? observations, CancellationToken cancellationToken)
    {
        FrontEndTraversalObservations.PassBoundary(observations, FrontEndPassStage.Collisions, begin: true);
        var root = input.Current;
        new ParameterPropertyCollisionValidator(passDiagnostics, programRoot: root)
        {
            TraversalObservations = observations,
            CancellationToken = cancellationToken,
        }.VisitAlgorithm(root);
        FrontEndTraversalObservations.PassBoundary(observations, FrontEndPassStage.Collisions, begin: false);
    }

    /// <summary>
    /// A1 recovery (F4), shared by self-dependent inference (parameter detection) and a refused B3-5★ signature selection
    /// (implicit-argument resolution): the unit is rejected and never forwarded, validated by the open-provider and output
    /// rules, exposure-settled or published — those read signatures and targets the undecided inputs leave open. Only the
    /// collision rule, which is monotone in the parameters a signature holds, runs, over the detected tree (see
    /// <see cref="ParameterPropertyCollisionValidator.ValidateAfterSelfDependentInference"/>).
    /// </summary>
    private static FrontEndResult RecoverAfterSelfDependentInference(ElaborationInput input, DiagnosticBag diagnostics,
        DiagnosticBag passDiagnostics, StaticStructureOperation operation, bool hasDeferredModuleRegions, CancellationToken cancellationToken)
    {
        // The recovery publishes the detected tree, which detection can deepen (a marked extension edge becomes a call with
        // a spread receiver), so the elaboration gate judges it before anything walks or publishes it.
        if (RejectOverDeepElaboration(input, cancellationToken) is { } overDeep)
            return overDeep;

        operation.CompleteLookups(input.Current);
        input.Current.CompletedStructure!.Facts.Seal(cancellationToken);
        cancellationToken.ThrowIfCancellationRequested();
        ValidateCollisionsAfterSelfDependentInference(input, passDiagnostics);
        return new(ElaboratedUserRoot(input.Take()), diagnostics, hasDeferredModuleRegions);
    }

    private static void ValidateCollisionsAfterSelfDependentInference(ElaborationInput input, DiagnosticBag passDiagnostics)
    {
        var root = input.Current;
        ParameterPropertyCollisionValidator.ValidateAfterSelfDependentInference(
            root, passDiagnostics, enclosingParameters: null, programRoot: root, importSite: null);
    }

    private static void ValidateOpenProviders(ElaborationInput input, DiagnosticBag passDiagnostics, HostOperations? hostOperations,
        FrontEndTraversalObservations? observations, CancellationToken cancellationToken)
    {
        FrontEndTraversalObservations.PassBoundary(observations, FrontEndPassStage.OpenProviders, begin: true);
        OpenProviderValidator.Validate(input.Current, passDiagnostics, hostOperations, observations, cancellationToken);
        FrontEndTraversalObservations.PassBoundary(observations, FrontEndPassStage.OpenProviders, begin: false);
    }

    private static void ValidateInferredParameterOutputs(ElaborationInput input, DiagnosticBag passDiagnostics,
        FrontEndTraversalObservations? observations, CancellationToken cancellationToken)
    {
        FrontEndTraversalObservations.PassBoundary(observations, FrontEndPassStage.Outputs, begin: true);
        InferredParameterOutputValidator.ValidateProgram(input.Current, passDiagnostics, observations, cancellationToken);
        FrontEndTraversalObservations.PassBoundary(observations, FrontEndPassStage.Outputs, begin: false);
    }

    private static void ValidateNeverPassingReads(ElaborationInput input, DiagnosticBag passDiagnostics, HostOperations? hostOperations,
        FrontEndTraversalObservations? observations, CancellationToken cancellationToken)
        => NeverPassingReadValidator.Validate(input.Current, passDiagnostics, hostOperations, observations, cancellationToken);

    private static void ResolveExposure(ElaborationInput input, HostOperations? hostOperations, ModuleUnits modules,
        FrontEndTraversalObservations? observations, CancellationToken cancellationToken)
    {
        FrontEndTraversalObservations.PassBoundary(observations, FrontEndPassStage.Exposure, begin: true);
        // The source entry: the resolved root carries this compilation's unsealed unit, whose operation the settlement
        // frames are charged to (PropertyExposureResolver.SettlementFrameWork).
        input.Put(PropertyExposureResolver.ResolveCompilation(
            input.Take(), observations, hostOperations, modules, input.TakeExposureElaborations(), cancellationToken));
        FrontEndTraversalObservations.PassBoundary(observations, FrontEndPassStage.Exposure, begin: false);
    }

    /// <summary>
    /// The tree and diagnostic list of ONE elaboration, handed from pass to pass (see the pass
    /// helpers above): the current tree is held here and nowhere else in the pipeline's frames.
    /// Built from the raw parse inside <see cref="Parse(string, DiagnosticBag)"/>, so not even the
    /// parse result record outlives the call that produced it.
    /// </summary>
    internal sealed class ElaborationInput
    {
        private Algorithm? _current;
        private int _rawGateHeight;

        private ElaborationInput(SyntaxParseResult syntax)
        {
            _current = syntax.SyntaxRoot;
            _rawGateHeight = syntax.FullyRecursiveHeight;
            Diagnostics = syntax.Diagnostics;
        }

        public DiagnosticBag Diagnostics { get; }

        /// <summary>
        /// The declaration identities of the exposure pass's classifications (<see cref="FrontEndElaborations"/>), handed
        /// over by the admission operation's frame, which ends before exposure; null when the operation's graph holds
        /// every declaration once and no deferred branch.
        /// </summary>
        public FrontEndElaborations? ExposureElaborations { get; set; }

        /// <summary>
        /// The tree the module loader received, as the host wrote it, when the loader deferred a branch: a run that selects a
        /// deferred branch compares the branch's raw body with the host's other written forms of its declarations, never with
        /// what the loader made of one (<see cref="WrittenDeclarations.WrittenForms"/>). Taken by admission, which keeps the
        /// written forms of a tree that repeats a declaration and drops the rest.
        /// </summary>
        public Algorithm? WrittenRoot { get; set; }

        /// <summary><see cref="WrittenRoot"/>, removed: admission owns it.</summary>
        public Algorithm? TakeWrittenRoot()
        {
            var written = WrittenRoot;
            WrittenRoot = null;
            return written;
        }

        /// <summary><see cref="ExposureElaborations"/>, removed: the exposure pass owns the table.</summary>
        public FrontEndElaborations? TakeExposureElaborations()
        {
            var elaborations = ExposureElaborations;
            ExposureElaborations = null;
            return elaborations;
        }

        /// <summary>The current tree, left in place (a read-only check or validation).</summary>
        public Algorithm Current
            => _current ?? throw new InvalidOperationException("Internal error: the elaboration tree was taken and not replaced.");

        /// <summary>The current tree, removed: the caller's pass owns it until it <see cref="Put"/>s its output.</summary>
        public Algorithm Take()
        {
            var current = Current;
            _current = null;
            _rawGateHeight = -1;
            return current;
        }

        public void Put(Algorithm next)
        {
            _current = next;
            _rawGateHeight = -1;
        }

        /// <summary>
        /// Whether the raw gate already measured the current tree within <paramref name="maxDepth"/>: the same immutable root
        /// under the same profile, so the walk would only repeat its answer. The height expires at the first handoff
        /// or replacement, including a handoff to the module loader before this gate. It holds no second root reference.
        /// </summary>
        public bool ConsumeRawGateMeasurement(int maxDepth)
        {
            var height = _rawGateHeight;
            _rawGateHeight = -1;
            return height >= 0 && height <= maxDepth;
        }

        public static ElaborationInput Parse(string source, DiagnosticBag diagnostics)
            => new(Parser.ParseSyntax(source, diagnostics));

        public static ElaborationInput Parse(
            string source,
            DiagnosticBag diagnostics,
            PatternComparisonObservations? comparisonObservations,
            CancellationToken cancellationToken)
            => new(Parser.ParseSyntax(
                source,
                initialNestingDebt: 0,
                diagnostics,
                comparisonObservations,
                cancellationToken,
                CancellationToken.None));
    }

    /// <summary>
    /// The program root after elaboration, as the <see cref="Algorithm.User"/> it is by
    /// construction: the parser's root is a user algorithm and every pass (module loading,
    /// parameter detection, implicit-argument resolution, exposure resolution) returns the variant it was given — a builtin as itself, a family as a
    /// family, a user algorithm as a user algorithm. The passes are total over the hierarchy
    /// for the NESTED algorithms they rewrite, so their entry points are base-typed and the
    /// type system states the root invariant here, once, with a fail-loud guard for the
    /// variant-changing pass that must never exist (pinned by <c>AlgorithmOwnershipTests</c>).
    /// </summary>
    private static Algorithm.User ElaboratedUserRoot(Algorithm elaboratedRoot)
        => elaboratedRoot as Algorithm.User
            ?? throw new InvalidOperationException(
                "Internal error: a front-end elaboration pass changed the variant of the program root " +
                $"to {elaboratedRoot.GetType().Name}.");
}

/// <summary>
/// Raw syntax result produced directly by the recursive-descent parser.
/// No front-end elaboration passes have run yet. <see cref="Diagnostics"/> is the operation's
/// bag the parse reported into; the front end keeps reporting into the same bag.
/// </summary>
internal sealed record SyntaxParseResult(Algorithm.User Root, DiagnosticBag Diagnostics)
{
    public Algorithm.User SyntaxRoot => Root;

    /// <summary>The weighted height the raw gate measured for <see cref="Root"/> (fully recursive profile); -1 when rejected.</summary>
    internal int FullyRecursiveHeight { get; init; } = -1;

    /// <summary>Whether the parse REPORTED an error — stored or dropped by the diagnostic budget.</summary>
    public bool HasErrors => Diagnostics.HasReportedErrors;

    /// <summary>
    /// The first declared <c>load</c> in this source, even if the diagnostic budget dropped its
    /// report. The loader names this position in the message while anchoring the span at the import.
    /// </summary>
    internal SourcePosition? FirstReservedBindingName { get; init; }
}

/// <summary>
/// Internal front-end result after load elaboration, parameter detection,
/// implicit argument resolution, and property exposure analysis.
/// </summary>
internal sealed record FrontEndResult(
    Algorithm.User ElaboratedRoot,
    IReadOnlyList<Diagnostic> Diagnostics,
    bool HasDeferredModuleRegions = false)
{
    public bool HasErrors => Diagnostics.Any(d => d.Severity == DiagnosticSeverity.Error);

    /// <summary>
    /// The public parse result, carrying the host operations the elaboration resolved names
    /// against. Its diagnostics are a read-only snapshot: the pipeline's working list never
    /// escapes, so no consumer can change a published result through a cast.
    /// </summary>
    public ParseResult ToParseResult(HostOperations? hostOperations = null)
        => new(ElaboratedRoot, SafeReadOnlyCollection.Over(Diagnostics.ToArray())) { HostOperations = hostOperations };
}
