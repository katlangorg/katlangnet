namespace KatLang.Optimizations.Sequences;

internal static class SequencePipelineOptimizer
{
    public const string FilterCountFusion = "filter.count -> countWhere";
    private const string GenericSourceKind = "generic source";
    private const string BuiltinRangeSourceKind = "builtin range";
    private const string SourceExecutionNotExecuted = "not executed";
    private const string SourceExecutionEagerCollection = "eager source collection";
    private const string SourceExecutionDirectRange = "direct range iteration";
    private const string SourceExecutionLazyPositions = "lazy source positions";

    // Canonical builtin spellings for the hot recognizer, cached once from the ONE
    // authoritative name owner (BuiltinRegistry -> BuiltinDescriptor.Name — the same
    // strings the runtime prelude binds to Algorithm.Builtin). Recognition probes
    // EVERY call and dot-call evaluation, so it must not re-derive an enum name per
    // probe; these are immutable and thread-safe by construction, never a second
    // hand-maintained spelling table.
    private static readonly string CountBuiltinName = BuiltinRegistry.GetBuiltin(BuiltinId.@count).Name;
    private static readonly string FilterBuiltinName = BuiltinRegistry.GetBuiltin(BuiltinId.@filter).Name;

    private enum FilterCountRecognitionStatus
    {
        NotRecognized,
        Fallback,
        Error,
        Recognized,
    }

    private readonly record struct BuiltinRangeSourceSyntax(
        Expr Function,
        OutputBundle Arguments,
        SourceSpan? Span);

    private readonly record struct FilterCountPipelinePreparation(
        FilterCountPipelineSyntax Syntax,
        Evaluator.ResolvedArgumentAlgorithm Predicate,
        Expr? PredicateExpression,
        BuiltinRangeSourceSyntax? DirectRangeSource,
        string DirectRangeFallbackReason);

    /// <summary>
    /// The one-call entry: <see cref="TryRecognize"/> followed by
    /// <see cref="TryExecuteRecognized"/>. The evaluator's dispatch funnel calls the
    /// two halves separately so the evaluation-services bundle is constructed only
    /// between them — after recognition said yes; this composition exists for callers
    /// (and white-box tests) that already hold a services bundle.
    /// </summary>
    internal static bool TryExecute(
        SequencePipelineInvocation invocation,
        SequencePipelineEvaluationServices services,
        Evaluator.EvalCtx ctx,
        ValEnv valEnv,
        SequencePipelineDiagnostics? diagnostics,
        out EvalResult<Evaluator.CountedResult> result)
    {
        result = default;
        return TryRecognize(invocation, ctx.EnableSequencePipelineOptimization, diagnostics, out var syntax)
            && TryExecuteRecognized(syntax, invocation, services, ctx, valEnv, diagnostics, out result);
    }

    /// <summary>
    /// The cheap pre-services gate: purely syntactic shape recognition plus the
    /// optimizer-enable gate. It needs ONLY the invocation (plus the flag and the
    /// optional diagnostics collector) — no evaluator services, no lookup, no
    /// evaluation or budget charge. With no diagnostics collector (the production
    /// shape) it is allocation-free; an explicitly attached collector may allocate
    /// only its diagnostic plan/records. Callers construct the
    /// <see cref="SequencePipelineEvaluationServices"/> bundle only after this returns
    /// true, so an ordinary non-candidate call or a fusion-disabled run never pays for
    /// the bundle's captured delegates. Diagnostics recording for syntactic
    /// near-misses and for the disabled fallback happens here, exactly as when the gate
    /// ran behind the services parameter.
    /// </summary>
    internal static bool TryRecognize(
        SequencePipelineInvocation invocation,
        bool enableSequencePipelineOptimization,
        SequencePipelineDiagnostics? diagnostics,
        out FilterCountPipelineSyntax syntax)
    {
        // Purely syntactic shape recognition: no lookup, no evaluation, no budget
        // charge. An expression that is not a filter-count pipeline therefore reaches
        // the generic evaluator having consumed nothing here.
        if (!TryRecognizeFilterCountSyntax(invocation, out syntax, out var syntaxFallbackReason))
        {
            if (syntaxFallbackReason is not null)
            {
                RecordFilterCountFallback(
                    diagnostics,
                    diagnostics is null
                        ? null
                        : CreateDiagnosticPlan(
                            syntax.Form,
                            syntax.Source,
                            predicateExpr: null,
                            predicateAlg: null),
                    syntaxFallbackReason);
            }

            return false;
        }

        if (!enableSequencePipelineOptimization)
        {
            RecordFilterCountFallback(
                diagnostics,
                diagnostics is null
                    ? null
                    : CreateDiagnosticPlan(
                        syntax.Form,
                        syntax.Source,
                        TryGetPredicateExpression(syntax),
                        predicateAlg: null),
                "sequence pipeline optimization disabled");
            return false;
        }

        return true;
    }

    /// <summary>
    /// Everything after <see cref="TryRecognize"/> said yes: lookup-based
    /// eligibility, the depth-charge commit point, source evaluation, and fused
    /// execution. Assumes gating and syntactic recognition already passed — callers
    /// reach it only through <see cref="TryRecognize"/> (directly, or via
    /// <see cref="TryExecute"/>).
    /// </summary>
    internal static bool TryExecuteRecognized(
        FilterCountPipelineSyntax syntax,
        SequencePipelineInvocation invocation,
        SequencePipelineEvaluationServices services,
        Evaluator.EvalCtx ctx,
        ValEnv valEnv,
        SequencePipelineDiagnostics? diagnostics,
        out EvalResult<Evaluator.CountedResult> result)
    {
        result = default;

        if (ctx.Budget.CheckContinuation() is { } terminal)
        {
            result = terminal;
            return true;
        }

        // Finish every PURE eligibility check before committing to fusion. In
        // particular, a lookup/shape fallback must not charge PeakDepth merely
        // because the tree looked like a candidate. That would make the
        // forced-generic oracle pass through the same accounting under review.
        var preparationStatus = TryPrepareFilterCountPipeline(
            syntax,
            invocation,
            services,
            diagnostics,
            out var preparation);
        if (preparationStatus is FilterCountRecognitionStatus.NotRecognized or FilterCountRecognitionStatus.Fallback)
            return false;
        if (preparationStatus != FilterCountRecognitionStatus.Recognized)
            throw new InvalidOperationException($"Unexpected filter-count preparation status '{preparationStatus}'.");

        // Supply cells add no invocation level. All eligibility checks are complete;
        // the source now executes once, and a failure after commitment is terminal.
        //
        // STRATEGY-NEUTRAL ACCOUNTING (Q-09b): the generic composition enters the `filter`
        // stage expression this pipeline elides through one EvalCounted dispatch head — the
        // first demand of the collection argument `count` (or the count dot edge's receiver)
        // forms for it — before anything of the stage is evaluated. Fusion records that same
        // expression-work checkpoint here, where nothing chargeable has happened since the
        // count expression's own head. Like the generic stage head's, its limit error is
        // returned undecorated, so it surfaces at the count expression's boundary.
        if (ctx.Budget.TryChargeExpressionNodeWork() is { } stageHeadLimit)
        {
            result = stageHeadLimit;
            return true;
        }

        var status = TryCreateFilterCountPlan(preparation, services, ctx, valEnv, diagnostics,
            out var plan, out result);
        if (status == FilterCountRecognitionStatus.Error) return true;
        if (status != FilterCountRecognitionStatus.Recognized)
            throw new InvalidOperationException($"Unexpected committed filter-count status '{status}'.");
        diagnostics?.RecordFilterCountFusionHit();
        result = plan!.SourcePlan is FilterCountSourcePlan.Generic { SourceItems: Evaluator.LazyIterationItems lazySource } lazyPlan
            ? ExecuteLazyFilterCount(plan, lazyPlan, lazySource.Positions, ctx, valEnv, diagnostics)
            : WithContext(plan.EvaluationSyntax, ctx, ExecuteFilterCount(plan, ctx, valEnv, diagnostics));
        return true;
    }

    private static string FormName(FilterCountPipelineForm form)
        => form switch
        {
            FilterCountPipelineForm.DotFilterDotCount => "dot-filter-dot-count",
            FilterCountPipelineForm.PlainCountDotFilter => "plain-count-dot-filter",
            FilterCountPipelineForm.PlainCountPlainFilter => "plain-count-plain-filter",
            _ => form.ToString(),
        };

    /// <summary>
    /// Everything after the purely syntactic shape match that can still reject fusion
    /// without evaluating source or callback code. No budget is charged here; the
    /// caller enters the collection-argument depth level only after this method returns
    /// <see cref="FilterCountRecognitionStatus.Recognized"/>. The optimizer-enable gate
    /// already ran in <see cref="TryRecognize"/>, before any services existed.
    /// </summary>
    private static FilterCountRecognitionStatus TryPrepareFilterCountPipeline(
        FilterCountPipelineSyntax syntax,
        SequencePipelineInvocation invocation,
        SequencePipelineEvaluationServices services,
        SequencePipelineDiagnostics? diagnostics,
        out FilterCountPipelinePreparation preparation)
    {
        preparation = default;

        var predicateExpr = TryGetPredicateExpression(syntax);
        var diagnosticPlan = diagnostics is null
            ? null
            : CreateDiagnosticPlan(syntax.Form, syntax.Source, predicateExpr, predicateAlg: null);

        if (!CountResolvesToBuiltin(invocation, services))
        {
            RecordFilterCountFallback(diagnostics, diagnosticPlan, "count does not resolve to builtin");
            return FilterCountRecognitionStatus.Fallback;
        }

        return syntax.Form switch
        {
            FilterCountPipelineForm.DotFilterDotCount or FilterCountPipelineForm.PlainCountDotFilter =>
                TryPrepareDotFilterCount(
                    syntax, services, diagnostics, predicateExpr, diagnosticPlan, out preparation),
            FilterCountPipelineForm.PlainCountPlainFilter =>
                TryPreparePlainFilterCount(
                    syntax, services, diagnostics, predicateExpr, diagnosticPlan, out preparation),
            _ => throw new InvalidOperationException($"Unsupported filter-count pipeline form '{syntax.Form}'."),
        };
    }

    private static bool TryRecognizeFilterCountSyntax(
        SequencePipelineInvocation invocation,
        out FilterCountPipelineSyntax syntax,
        out string? fallbackReason)
    {
        syntax = default;
        fallbackReason = null;

        return invocation.Kind switch
        {
            SequencePipelineInvocationKind.DotCall => TryRecognizeDotFilterDotCount(
                invocation.DotTarget!,
                invocation.DotName!,
                invocation.DotArgs,
                out syntax),
            SequencePipelineInvocationKind.PlainCall => TryRecognizePlainCountFilter(
                invocation.PlainFunction!,
                invocation.PlainArgs!,
                out syntax,
                out fallbackReason),
            _ => false,
        };
    }

    private static bool TryRecognizeDotFilterDotCount(
        Expr target,
        string name,
        OutputBundle? argsOpt,
        out FilterCountPipelineSyntax syntax)
    {
        if (name == CountBuiltinName
            && argsOpt is null
            && target is Expr.DotCall(var source, var filterName, var filterArgs)
            && filterName == FilterBuiltinName)
        {
            syntax = new FilterCountPipelineSyntax(
                FilterCountPipelineForm.DotFilterDotCount,
                source,
                FilterExpression: target,
                filterArgs,
                PlainFilterFunction: null,
                PlainFilterArgs: null);
            return true;
        }

        syntax = default;
        return false;
    }

    private static bool TryRecognizePlainCountFilter(
        Expr function,
        OutputBundle args,
        out FilterCountPipelineSyntax syntax,
        out string? fallbackReason)
    {
        syntax = default;
        fallbackReason = null;

        if (function is not Expr.Resolve(var countName) || countName != CountBuiltinName)
            return false;

        if (args.Count != 1)
        {
            if (TryFindFilterCountSourceCandidate(args, out syntax))
                fallbackReason = "unsupported count argument shape";

            return false;
        }

        // Under fixed collection-object arity the valid plain composition is
        // the BARE one-argument form — `count(filter(src, pred))` or
        // `count(src.filter(pred))` — where the filter result is count's one
        // collection argument. A spread form such as `count(filter(...)*)`
        // supplies the spread items as separate arguments and is an ordinary
        // arity error, so it must NOT be recognized: it falls back to the
        // generic evaluator, which reports the arity mismatch.
        var countSource = args[0];
        if (countSource is Expr.SequenceSpread)
            return false;

        if (countSource is Expr.DotCall(var dotSource, var filterName, var dotFilterArgs)
            && filterName == FilterBuiltinName)
        {
            syntax = new FilterCountPipelineSyntax(
                FilterCountPipelineForm.PlainCountDotFilter,
                dotSource,
                FilterExpression: countSource,
                dotFilterArgs,
                PlainFilterFunction: null,
                PlainFilterArgs: null);
            return true;
        }

        if (countSource is Expr.Call(var filterFunction, var plainFilterArgs)
            && IsFilterFunctionCandidate(filterFunction))
        {
            var plainSource = plainFilterArgs.Count > 0
                ? plainFilterArgs[0]
                : countSource;
            syntax = new FilterCountPipelineSyntax(
                FilterCountPipelineForm.PlainCountPlainFilter,
                plainSource,
                FilterExpression: countSource,
                DotFilterArgs: null,
                filterFunction,
                plainFilterArgs);
            return true;
        }

        return false;
    }

    private static bool TryFindFilterCountSourceCandidate(
        IReadOnlyList<Expr> expressions,
        out FilterCountPipelineSyntax syntax)
    {
        // This is still the pre-services syntactic gate. Iterate by index so an
        // OutputBundle reached through IReadOnlyList<Expr> cannot allocate its
        // interface enumerator on a wrong-arity count near miss.
        for (var index = 0; index < expressions.Count; index++)
        {
            var expression = expressions[index];
            var candidate = UnwrapSpread(expression);

            if (candidate is Expr.DotCall(var dotSource, var filterName, var dotFilterArgs)
                && filterName == FilterBuiltinName)
            {
                syntax = new FilterCountPipelineSyntax(
                    FilterCountPipelineForm.PlainCountDotFilter,
                    dotSource,
                    FilterExpression: candidate,
                    dotFilterArgs,
                    PlainFilterFunction: null,
                    PlainFilterArgs: null);
                return true;
            }

            if (candidate is Expr.Call(var filterFunction, var plainFilterArgs)
                && IsFilterFunctionCandidate(filterFunction))
            {
                var plainSource = plainFilterArgs.Count > 0
                    ? UnwrapSpread(plainFilterArgs[0])
                    : candidate;
                syntax = new FilterCountPipelineSyntax(
                    FilterCountPipelineForm.PlainCountPlainFilter,
                    plainSource,
                    FilterExpression: candidate,
                    DotFilterArgs: null,
                    filterFunction,
                    plainFilterArgs);
                return true;
            }
        }

        syntax = default;
        return false;
    }

    private static bool IsFilterFunctionCandidate(Expr function)
        => function is Expr.Resolve(var name) && name == FilterBuiltinName;

    // Returns the innermost operand of a (possibly nested) unary spread, or the
    // expression unchanged when it is not a spread. This is a recognition
    // helper, not a general semantic rewrite: chained spread can open more than
    // one list boundary (`[[7]]**` differs from one layer).
    // Callers use the peeled form only to identify an unsupported
    // filter/count candidate for diagnostics, never to execute it.
    private static Expr UnwrapSpread(Expr expression)
    {
        while (expression is Expr.SequenceSpread(var supplied))
            expression = supplied;
        return expression;
    }

    private static FilterCountRecognitionStatus TryPrepareDotFilterCount(
        FilterCountPipelineSyntax syntax,
        SequencePipelineEvaluationServices services,
        SequencePipelineDiagnostics? diagnostics,
        Expr? predicateExpr,
        SequencePipelinePlan? diagnosticPlan,
        out FilterCountPipelinePreparation preparation)
    {
        preparation = default;

        if (syntax.DotFilterArgs is null || syntax.DotFilterArgs.Count == 0)
        {
            RecordFilterCountFallback(diagnostics, diagnosticPlan, "unsupported filter argument shape");
            return FilterCountRecognitionStatus.Fallback;
        }

        if (syntax.DotFilterArgs.Count != 1)
        {
            RecordFilterCountFallback(diagnostics, diagnosticPlan, "unsupported extra arguments");
            return FilterCountRecognitionStatus.Fallback;
        }

        if (syntax.DotFilterArgs[0] is Expr.SequenceSpread)
        {
            RecordFilterCountFallback(diagnostics, diagnosticPlan, "unsupported explicit spread argument");
            return FilterCountRecognitionStatus.Fallback;
        }

        // DOT-CALL PASSES A VALUE: a spread receiver (host-built; the fluent
        // `R*.filter(P)` lowers to the plain call `filter(R*, P)`) supplies its
        // items as ordinary argument slots, which changes the supplied argument
        // count of the fixed `filter(collection, predicate)` signature — an
        // ordinary arity error the generic evaluator must report.
        if (syntax.Source is Expr.SequenceSpread)
        {
            RecordFilterCountFallback(diagnostics, diagnosticPlan, "spread receiver supplies ordinary argument slots");
            return FilterCountRecognitionStatus.Fallback;
        }

        // The probe consumes the ORIGINAL filter dot-edge node, so the
        // elaborated fact (the lexical-fallback identity) gates
        // fusion exactly as they gate generic dispatch.
        var filterLookupFallbackReason = services.GetDotCallLexicalBuiltinFallbackReason(
            (Expr.DotCall)syntax.FilterExpression,
            BuiltinId.@filter);
        if (filterLookupFallbackReason is not null)
        {
            RecordFilterCountFallback(diagnostics, diagnosticPlan, filterLookupFallbackReason);
            return FilterCountRecognitionStatus.Fallback;
        }

        // Resolve the filter predicate BEFORE evaluating the source. Predicate
        // resolution is a non-observing eligibility check: it resolves the
        // predicate argument to an algorithm (lazy wrap / name lookup) and NEVER
        // iterates `syntax.Source`. Doing it here — before any source evaluation —
        // is what enforces the no-double-evaluation invariant: every fallback
        // (unsupported shape, predicate resolution failure) happens while the
        // source is still untouched, so the generic evaluator evaluates the source
        // exactly once. Both spellings resolve the ordinary argument algorithms
        // before evaluating their values, so a resolution fallback leaves error
        // ordering to that same generic funnel.
        var predicateArgsR = services.ResolveArgumentAlgorithms(syntax.DotFilterArgs);
        if (predicateArgsR.IsError)
        {
            RecordFilterCountFallback(diagnostics, diagnosticPlan, "filter argument resolution failed");
            return FilterCountRecognitionStatus.Fallback;
        }

        if (predicateArgsR.Value.Count != 1)
        {
            RecordFilterCountFallback(diagnostics, diagnosticPlan, "unsupported filter argument shape");
            return FilterCountRecognitionStatus.Fallback;
        }

        var predicateAlg = predicateArgsR.Value[0];

        var isDirectRange = TryRecognizeBuiltinRangeSource(
            syntax.Source,
            services,
            out var directRangeSource,
            out var directRangeFallbackReason);
        preparation = new FilterCountPipelinePreparation(
            syntax,
            predicateAlg,
            predicateExpr,
            isDirectRange ? directRangeSource : null,
            directRangeFallbackReason);
        return FilterCountRecognitionStatus.Recognized;
    }

    private static FilterCountRecognitionStatus TryPreparePlainFilterCount(
        FilterCountPipelineSyntax syntax,
        SequencePipelineEvaluationServices services,
        SequencePipelineDiagnostics? diagnostics,
        Expr? predicateExpr,
        SequencePipelinePlan? diagnosticPlan,
        out FilterCountPipelinePreparation preparation)
    {
        preparation = default;

        var filterFunction = syntax.PlainFilterFunction!;
        var filterArgs = syntax.PlainFilterArgs!;

        // Fixed collection-object arity: `filter(collection, predicate)` is
        // exactly two arguments, and a spread argument would change the
        // supplied argument count — such a program is an ordinary arity error
        // and must fall back so the generic evaluator reports it.
        if (filterArgs.Count != 2)
        {
            RecordFilterCountFallback(diagnostics, diagnosticPlan, "unsupported filter argument shape");
            return FilterCountRecognitionStatus.Fallback;
        }

        if (filterArgs.Any(static expr => expr is Expr.SequenceSpread))
        {
            RecordFilterCountFallback(diagnostics, diagnosticPlan, "spread argument follows ordinary fixed arity");
            return FilterCountRecognitionStatus.Fallback;
        }

        var filterCalleeR = services.ResolveAlgorithm(filterFunction);
        if (filterCalleeR.IsError || !IsBuiltin(filterCalleeR.Value, BuiltinId.@filter))
        {
            RecordFilterCountFallback(diagnostics, diagnosticPlan, "filter does not resolve to builtin");
            return FilterCountRecognitionStatus.Fallback;
        }

        var filterArgAlgsR = services.ResolveArgumentAlgorithms(filterArgs);
        if (filterArgAlgsR.IsError)
        {
            RecordFilterCountFallback(diagnostics, diagnosticPlan, "filter argument resolution failed");
            return FilterCountRecognitionStatus.Fallback;
        }

        if (filterArgAlgsR.Value.Count != 2)
        {
            RecordFilterCountFallback(diagnostics, diagnosticPlan, "unsupported filter argument shape");
            return FilterCountRecognitionStatus.Fallback;
        }

        // Plain `count(filter(SOURCE, pred))` only fuses a direct builtin-range
        // source. Recognition is lookup-only and never evaluates range bounds or a
        // generic/non-range source, so a fallback remains budget- and side-effect-free.
        if (!TryRecognizeBuiltinRangeSource(
            syntax.Source,
            services,
            out var directRangeSource,
            out var directRangeFallbackReason))
        {
            diagnostics?.RecordDirectRangeFusionFallback(directRangeFallbackReason);
            RecordFilterCountFallback(diagnostics, diagnosticPlan, "non-range source for plain filter-count");
            return FilterCountRecognitionStatus.Fallback;
        }

        var predicateAlg = filterArgAlgsR.Value[1];
        preparation = new FilterCountPipelinePreparation(
            syntax,
            predicateAlg,
            predicateExpr,
            directRangeSource,
            DirectRangeFallbackReason: "");
        return FilterCountRecognitionStatus.Recognized;
    }

    /// <summary>
    /// Lookup-only direct-range recognition. This method never evaluates a bound or a
    /// generic source, which lets the caller establish the exact depth-charge commit
    /// point after every possible optimizer fallback.
    /// </summary>
    private static bool TryRecognizeBuiltinRangeSource(
        Expr source,
        SequencePipelineEvaluationServices services,
        out BuiltinRangeSourceSyntax rangeSource,
        out string fallbackReason)
    {
        // Both callers reject spread slots before this probe: a spread supplies
        // separate ordinary arguments, so it cannot be peeled into a collection
        // argument merely because its operand is a range call.

        if (source is not Expr.Call(var function, var callArgs))
        {
            rangeSource = default;
            fallbackReason = "source is not builtin range";
            return false;
        }

        var calleeR = services.ResolveAlgorithm(function);
        if (calleeR.IsError || !IsBuiltin(calleeR.Value, BuiltinId.@range))
        {
            rangeSource = default;
            fallbackReason = "source is not builtin range";
            return false;
        }

        if (callArgs.Count != 2)
        {
            rangeSource = default;
            fallbackReason = "range argument shape unsupported";
            return false;
        }

        rangeSource = new BuiltinRangeSourceSyntax(function, callArgs, source.Span);
        fallbackReason = "";
        return true;
    }

    /// <summary>
    /// The committed fused region. The caller holds the outer collection-argument
    /// depth level across source evaluation and the later callbacks. No fallback is
    /// possible from here: a failed SOURCE is the pipeline's verdict, exactly as the
    /// generic call-item assembly of <c>filter(R, P)</c> reports it in BOTH spellings (a
    /// dot receiver is the ordinary first argument; dot-call passes a value) — assembly
    /// never value-evaluates the predicate, a CALLBACK slot (CALL-03), so no predicate
    /// outcome can precede, follow, or replace the source failure, whether it is ordinary
    /// (deferred to binding by the generic path, where it is the first failure raised) or
    /// a resource limit (terminal at once, <see cref="Evaluator.IsDeferrableEvaluationFailure"/>).
    /// </summary>
    private static FilterCountRecognitionStatus TryCreateFilterCountPlan(
        FilterCountPipelinePreparation preparation,
        SequencePipelineEvaluationServices services,
        Evaluator.EvalCtx ctx,
        ValEnv valEnv,
        SequencePipelineDiagnostics? diagnostics,
        out FilterCountPipelinePlan? plan,
        out EvalResult<Evaluator.CountedResult> result)
    {
        plan = null;
        result = default;

        FilterCountSourcePlan sourcePlan;
        if (preparation.DirectRangeSource is { } directRangeSource)
        {
            var rangeR = WithContext(
                preparation.Syntax,
                ctx,
                EvaluateDirectRangeSource(directRangeSource, services, ctx));
            if (rangeR.IsError)
            {
                result = rangeR.Error;
                return FilterCountRecognitionStatus.Error;
            }

            sourcePlan = new FilterCountSourcePlan.DirectRange(rangeR.Value);
        }
        else
        {
            if (preparation.Syntax.Form == FilterCountPipelineForm.PlainCountPlainFilter)
                throw new InvalidOperationException("A committed plain filter-count pipeline must have a direct range source.");

            diagnostics?.RecordDirectRangeFusionFallback(preparation.DirectRangeFallbackReason);
            var sourceItemsR = WithContext(
                preparation.Syntax,
                ctx,
                services.EvaluateDotReceiverIterationItems(preparation.Syntax.Source));
            if (sourceItemsR.IsError)
            {
                // Same slot-assembly parity as the direct-range branch.
                result = sourceItemsR.Error;
                return FilterCountRecognitionStatus.Error;
            }

            sourcePlan = new FilterCountSourcePlan.Generic(
                sourceItemsR.Value,
                preparation.DirectRangeFallbackReason);
        }

        // Retain the callback cell in the plan. Its identity is projected only if
        // execution reaches the first element, exactly as ordinary filter does.
        var sourceKind = SourceKind(sourcePlan);
        plan = new FilterCountPipelinePlan(
            preparation.Syntax.Source,
            sourcePlan,
            preparation.Predicate,
            preparation.Syntax.Form,
            preparation.PredicateExpression,
            preparation.Syntax,
            diagnostics is null
                ? null
                : CreateDiagnosticPlan(
                    preparation.Syntax.Form,
                    preparation.Syntax.Source,
                    preparation.PredicateExpression,
                    preparation.Predicate.Algorithm,
                    sourceKind));
        return FilterCountRecognitionStatus.Recognized;
    }

    /// <summary>
    /// The elided <c>range(a, b)</c> source of the generic <c>filter</c> stage. The generic
    /// stage demands its collection argument — the range call — through one more EvalCounted
    /// dispatch head before the range call's own evaluation, inside the stage's diagnostic
    /// boundary (the caller's <see cref="WithContext{T}"/>, so a limit there carries the
    /// filter expression's span) and outside the range call's own (which
    /// <see cref="SequencePipelineEvaluationServices.EvaluateRangeCallArguments"/> applies).
    /// Fusion records that checkpoint here, then evaluates the bounds exactly as the generic
    /// range does, which also RESERVES the item slots the generic range materializes.
    /// </summary>
    private static EvalResult<Evaluator.InclusiveRange> EvaluateDirectRangeSource(
        BuiltinRangeSourceSyntax directRangeSource,
        SequencePipelineEvaluationServices services,
        Evaluator.EvalCtx ctx)
    {
        if (ctx.Budget.TryChargeExpressionNodeWork() is { } rangeHeadLimit)
            return rangeHeadLimit;

        return services.EvaluateRangeCallArguments(
            directRangeSource.Function,
            directRangeSource.Arguments,
            directRangeSource.Span);
    }

    /// <summary>
    /// RESERVES the item slots of the list the generic <c>filter</c> stage materializes for its
    /// kept items (<c>Evaluator.EvalFilterCounted</c> → <c>MakeCollectionListResult</c>; the
    /// empty list of an empty source included), at the same point — after the last predicate
    /// call, before <c>count</c> reads it — without building the list. The limit error is
    /// unspanned like the generic reservation's; the caller's <see cref="WithContext{T}"/>
    /// positions it at the filter expression, as the generic stage boundary does.
    /// </summary>
    private static EvalError? ReserveKeptItems(Evaluator.EvalCtx ctx, long keptCount)
        => ctx.Budget.TryReserveCollection(keptCount);

    private static EvalResult<Evaluator.CountedResult> ExecuteFilterCount(
        FilterCountPipelinePlan plan,
        Evaluator.EvalCtx ctx,
        ValEnv valEnv,
        SequencePipelineDiagnostics? diagnostics)
    {
        var emptySource = plan.SourcePlan switch
        {
            FilterCountSourcePlan.Generic generic => generic.SourceItems.Count == 0,
            FilterCountSourcePlan.DirectRange range => Evaluator.CountInclusiveRangeValues(range.Range) == 0,
        };
        Algorithm? predicate = null;
        if (!emptySource)
        {
            var projected = Evaluator.PrepareFilterPredicateArgument(plan.Predicate, ctx, valEnv);
            if (projected.IsError) return projected.Error;
            predicate = projected.Value;
        }

        return plan.SourcePlan switch
        {
            FilterCountSourcePlan.DirectRange directRange =>
                ExecuteRangeFilterCount(plan, directRange.Range, predicate, ctx, valEnv, diagnostics),
            FilterCountSourcePlan.Generic generic =>
                ExecuteGenericFilterCount(plan, generic, predicate, ctx, valEnv, diagnostics),
        };
    }

    /// <summary>
    /// The fused count over a receiver EVALUATED ON DEMAND (lazy collections, issue #204): the
    /// generic <c>filter</c> stage's own scan, without its verdict cells. Each source position is
    /// found and read just before its predicate runs; the predicate is projected when the first
    /// position exists (an empty receiver projects nothing); the kept count is reserved after the
    /// last predicate, as the completed scan reserves it.
    /// </summary>
    private static EvalResult<Evaluator.CountedResult> ExecuteLazyFilterCount(
        FilterCountPipelinePlan plan,
        FilterCountSourcePlan.Generic sourcePlan,
        Evaluator.LazyList positions,
        Evaluator.EvalCtx ctx,
        ValEnv valEnv,
        SequencePipelineDiagnostics? diagnostics)
    {
        var diagnosticKey = diagnostics?.RecordPipelineDiagnostic(
            plan.Diagnostics!,
            optimized: true,
            fallbackReason: null,
            sourceExecution: SourceExecutionLazyPositions,
            sourceExecutionFallbackReason: sourcePlan.DirectRangeFallbackReason);

        Algorithm? predicate = null;
        long predicateCalls = 0;
        long keptCount = 0;
        var index = 0;
        EvalError? failure = null;
        bool discoveryFailed;
        for (; ; index++)
        {
            var itemR = Evaluator.ReadFilterSourcePosition(positions, index, out discoveryFailed);
            if (itemR.IsError)
            {
                failure = itemR.Error;
                break;
            }

            if (itemR.Value is not { } item)
                break;

            if (predicate is null)
            {
                var projected = Evaluator.PrepareFilterPredicateArgument(plan.Predicate, ctx, valEnv);
                if (projected.IsError)
                {
                    failure = projected.Error;
                    break;
                }

                predicate = projected.Value;
            }

            var predicateR = Evaluator.EvalFilterPredicateTruth(predicate, item, index, ctx, valEnv);
            predicateCalls++;
            if (predicateR.IsError)
            {
                failure = predicateR.Error;
                break;
            }

            if (predicateR.Value)
                keptCount++;
        }

        failure ??= ReserveKeptItems(ctx, keptCount);
        diagnostics?.RecordFilterCountPredicateCalls(predicateCalls);
        diagnostics?.RecordPipelineExecution(
            diagnosticKey,
            index,
            predicateCalls,
            resultCount: failure is null ? keptCount : null,
            avoidedFilteredResultMaterializationCount: keptCount,
            avoidedSourceMaterializationCount: 0);
        diagnostics?.RecordAvoidedFilteredResultMaterialization(keptCount);
        if (failure is null)
            return EvalResult<Evaluator.CountedResult>.Ok(new Evaluator.CountedResult(new Result.Atom(keptCount), 1));

        // The ordinary scan discovers a position before it enters the outer filter's verdict.
        // Only reading that position, judging it and reserving the accepted items belong to this stage.
        return discoveryFailed ? failure : WithContext<Evaluator.CountedResult>(plan.EvaluationSyntax, ctx, failure);
    }

    private static EvalResult<Evaluator.CountedResult> ExecuteGenericFilterCount(
        FilterCountPipelinePlan plan,
        FilterCountSourcePlan.Generic sourcePlan,
        Algorithm? predicate,
        Evaluator.EvalCtx ctx,
        ValEnv valEnv,
        SequencePipelineDiagnostics? diagnostics)
    {
        var diagnosticKey = diagnostics?.RecordPipelineDiagnostic(
            plan.Diagnostics!,
            optimized: true,
            fallbackReason: null,
            sourceExecution: SourceExecutionEagerCollection,
            sourceExecutionFallbackReason: sourcePlan.DirectRangeFallbackReason);

        long predicateCalls = 0;
        long keptCount = 0;

        for (var index = 0; index < sourcePlan.SourceItems.Count; index++)
        {
            var predicateR = Evaluator.EvalFilterPredicateTruth(predicate!, sourcePlan.SourceItems[index], index, ctx, valEnv);
            predicateCalls++;

            if (predicateR.IsError)
            {
                diagnostics?.RecordFilterCountPredicateCalls(predicateCalls);
                diagnostics?.RecordPipelineExecution(
                    diagnosticKey,
                    sourcePlan.SourceItems.Count,
                    predicateCalls,
                    resultCount: null,
                    avoidedFilteredResultMaterializationCount: keptCount,
                    avoidedSourceMaterializationCount: 0);
                diagnostics?.RecordAvoidedFilteredResultMaterialization(keptCount);
                return predicateR.Error;
            }

            if (predicateR.Value)
                keptCount++;
        }

        if (ReserveKeptItems(ctx, keptCount) is { } keptLimit)
        {
            diagnostics?.RecordFilterCountPredicateCalls(predicateCalls);
            diagnostics?.RecordPipelineExecution(
                diagnosticKey,
                sourcePlan.SourceItems.Count,
                predicateCalls,
                resultCount: null,
                avoidedFilteredResultMaterializationCount: keptCount,
                avoidedSourceMaterializationCount: 0);
            diagnostics?.RecordAvoidedFilteredResultMaterialization(keptCount);
            return keptLimit;
        }

        // Match the generic composition: filter materializes its kept items as
        // ONE list value, and `count` opens exactly that one
        // list boundary through the shared builtin collection-item view, so the
        // fused count is always the kept-item count — a lone kept sequence
        // value (or list value) stays one exact element and counts as one.
        diagnostics?.RecordFilterCountPredicateCalls(predicateCalls);
        diagnostics?.RecordPipelineExecution(
            diagnosticKey,
            sourcePlan.SourceItems.Count,
            predicateCalls,
            keptCount,
            avoidedFilteredResultMaterializationCount: keptCount,
            avoidedSourceMaterializationCount: 0);
        diagnostics?.RecordAvoidedFilteredResultMaterialization(keptCount);

        return EvalResult<Evaluator.CountedResult>.Ok(
            new Evaluator.CountedResult(new Result.Atom(keptCount), 1));
    }

    private static EvalResult<Evaluator.CountedResult> ExecuteRangeFilterCount(
        FilterCountPipelinePlan plan,
        Evaluator.InclusiveRange range,
        Algorithm? predicate,
        Evaluator.EvalCtx ctx,
        ValEnv valEnv,
        SequencePipelineDiagnostics? diagnostics)
    {
        diagnostics?.RecordDirectRangeFusionHit();

        var sourceCount = Evaluator.CountInclusiveRangeValues(range);
        var diagnosticKey = diagnostics?.RecordPipelineDiagnostic(
            plan.Diagnostics!,
            optimized: true,
            fallbackReason: null,
            sourceExecution: SourceExecutionDirectRange,
            sourceExecutionFallbackReason: null);

        long predicateCalls = 0;
        long keptCount = 0;
        long sourceItemsSeen = 0;

        foreach (var value in Evaluator.EnumerateInclusiveRangeValues(range))
        {
            var item = new Evaluator.CountedResult(new Result.Atom(value), 1);
            var predicateIndex = predicateCalls <= int.MaxValue ? (int)predicateCalls : int.MaxValue;
            var predicateR = Evaluator.EvalFilterPredicateTruth(predicate!, item, predicateIndex, ctx, valEnv);
            predicateCalls++;
            sourceItemsSeen++;

            if (predicateR.IsError)
            {
                diagnostics?.RecordFilterCountPredicateCalls(predicateCalls);
                diagnostics?.RecordPipelineExecution(
                    diagnosticKey,
                    sourceItemsSeen,
                    predicateCalls,
                    resultCount: null,
                    avoidedFilteredResultMaterializationCount: keptCount,
                    avoidedSourceMaterializationCount: sourceCount);
                diagnostics?.RecordAvoidedFilteredResultMaterialization(keptCount);
                diagnostics?.RecordAvoidedSourceMaterialization(sourceCount);
                return predicateR.Error;
            }

            if (predicateR.Value)
                keptCount++;
        }

        if (ReserveKeptItems(ctx, keptCount) is { } keptLimit)
        {
            diagnostics?.RecordFilterCountPredicateCalls(predicateCalls);
            diagnostics?.RecordPipelineExecution(
                diagnosticKey,
                sourceItemsSeen,
                predicateCalls,
                resultCount: null,
                avoidedFilteredResultMaterializationCount: keptCount,
                avoidedSourceMaterializationCount: sourceCount);
            diagnostics?.RecordAvoidedFilteredResultMaterialization(keptCount);
            diagnostics?.RecordAvoidedSourceMaterialization(sourceCount);
            return keptLimit;
        }

        diagnostics?.RecordFilterCountPredicateCalls(predicateCalls);
        diagnostics?.RecordPipelineExecution(
            diagnosticKey,
            sourceItemsSeen,
            predicateCalls,
            keptCount,
            avoidedFilteredResultMaterializationCount: keptCount,
            avoidedSourceMaterializationCount: sourceCount);
        diagnostics?.RecordAvoidedFilteredResultMaterialization(keptCount);
        diagnostics?.RecordAvoidedSourceMaterialization(sourceCount);

        return EvalResult<Evaluator.CountedResult>.Ok(
            new Evaluator.CountedResult(new Result.Atom(keptCount), 1));
    }

    private static bool CountResolvesToBuiltin(
        SequencePipelineInvocation invocation,
        SequencePipelineEvaluationServices services)
        => invocation.Kind switch
        {
            // The dot form probes through the shared evaluator legality check
            // on the ORIGINAL count dot-edge node, so fusion observes exactly
            // the generic dispatch: a parameter-bound member falls back to the
            // generic path, which resolves the stored fallback identity
            // instead of the builtin.
            SequencePipelineInvocationKind.DotCall => services.GetDotCallLexicalBuiltinFallbackReason(
                invocation.Dot!,
                BuiltinId.@count) is null,
            SequencePipelineInvocationKind.PlainCall => invocation.PlainCallee is { } callee
                && IsBuiltin(callee, BuiltinId.@count),
            _ => false,
        };

    private static bool IsBuiltin(Algorithm algorithm, BuiltinId expectedBuiltin)
        => algorithm is Algorithm.Builtin(var builtin) && builtin == expectedBuiltin;

    private static Expr? TryGetPredicateExpression(FilterCountPipelineSyntax syntax)
        => syntax.Form switch
        {
            FilterCountPipelineForm.DotFilterDotCount or FilterCountPipelineForm.PlainCountDotFilter =>
                syntax.DotFilterArgs is { Count: 1 } ? syntax.DotFilterArgs[0] : null,
            FilterCountPipelineForm.PlainCountPlainFilter =>
                syntax.PlainFilterArgs is { Count: 2 } ? syntax.PlainFilterArgs[1] : null,
            _ => null,
        };

    private static ErrorContext EvaluationContext(
        FilterCountPipelineSyntax syntax,
        Evaluator.EvalCtx ctx)
        => syntax.Form switch
        {
            FilterCountPipelineForm.DotFilterDotCount or FilterCountPipelineForm.PlainCountDotFilter =>
                new DotCallContext(
                    Evaluator.DotReceiverDiagnosticExprName(syntax.Source, ctx),
                    FilterBuiltinName),
            FilterCountPipelineForm.PlainCountPlainFilter =>
                new CallContext(Evaluator.CallDiagnosticExprName(syntax.PlainFilterFunction!, ctx)),
            _ => throw new InvalidOperationException($"Unsupported filter-count pipeline form '{syntax.Form}'."),
        };

    /// <summary>
    /// Reproduces the DIAGNOSTIC BOUNDARY of the <c>filter</c> expression that fusion
    /// elided. The generic evaluator dispatches that expression as
    /// <c>WithSpan(filterExpr.Span, WithCallCtx/WithDotCallCtx(...))</c>; the fused
    /// pipeline never evaluates the node, so both halves have to be applied here.
    /// <para>Without the span half, a stage error that arrives with NO span (a callback
    /// <see cref="EvalError.BadArity"/>, for example) floated up to the enclosing
    /// <c>count(...)</c> expression and was stamped with the count span. It is
    /// <c>AtSpanIfMissing</c> semantics, so an error that already carries a more
    /// specific inner span (a division by zero inside the predicate) keeps it.</para>
    /// <para>Resource-limit errors never get extra CONTEXT, matching the evaluator: the
    /// limit belongs to the run, not to the pipeline stage that happened to reach it.
    /// Span attribution is unconditional, exactly as in <c>Evaluator.WithSpan</c>.</para>
    /// </summary>
    private static EvalResult<T> WithContext<T>(
        FilterCountPipelineSyntax syntax,
        Evaluator.EvalCtx ctx,
        EvalResult<T> result)
        => Evaluator.WithSpan(
            syntax.FilterExpression.Span,
            result.IsError && !result.Error.IsTerminalForRun
                ? new EvalError.WithContext(EvaluationContext(syntax, ctx), result.Error) { Span = result.Error.Span }
                : result);

    private static void RecordFilterCountFallback(
        SequencePipelineDiagnostics? diagnostics,
        SequencePipelinePlan? plan,
        string reason)
    {
        if (diagnostics is null)
            return;

        diagnostics.RecordFilterCountFusionFallback(reason);
        diagnostics.RecordPipelineDiagnostic(
            plan!,
            optimized: false,
            fallbackReason: reason,
            sourceExecution: SourceExecutionNotExecuted,
            sourceExecutionFallbackReason: null);
    }

    private static SequencePipelinePlan CreateDiagnosticPlan(
        FilterCountPipelineForm form,
        Expr source,
        Expr? predicateExpr,
        Algorithm? predicateAlg,
        string sourceKind = GenericSourceKind)
    {
        var sourceSummary = SequencePipelineSourceSummary(source);
        var predicateSummary = SequencePipelinePredicateSummary(predicateExpr, predicateAlg);
        var formSummary = FormName(form);
        return new SequencePipelinePlan(
            Identity: $"filter-count:{formSummary}:{sourceSummary}:{predicateSummary}",
            Summary: "filter-count",
            Form: formSummary,
            Fusion: FilterCountFusion,
            SourceKind: sourceKind,
            SourceSummary: sourceSummary,
            PredicateSummary: predicateSummary);
    }

    private static string SourceKind(FilterCountSourcePlan sourcePlan)
        => sourcePlan switch
        {
            FilterCountSourcePlan.DirectRange => BuiltinRangeSourceKind,
            FilterCountSourcePlan.Generic => GenericSourceKind,
        };

    private static string SequencePipelineSourceSummary(Expr source)
        => source is Expr.Call(Expr.Resolve(var name), _)
            ? $"{name}(...)"
            : Evaluator.OpenExprName(source);

    private static string SequencePipelinePredicateSummary(
        Expr? predicateExpr,
        Algorithm? predicateAlg)
    {
        if (predicateAlg is not null && Evaluator.TryGetAlgorithmPath(predicateAlg) is { } path)
            return path;

        if (predicateExpr is not null)
            return Evaluator.OpenExprName(predicateExpr);

        return "(unknown)";
    }
}
