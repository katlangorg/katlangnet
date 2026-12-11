using System.Collections;
using System.Numerics;
using System.Runtime.CompilerServices;
using KatLang.Evaluation;
using KatLang.Evaluation.Caching;
using KatLang.Optimizations.Loops;
using KatLang.Optimizations.Sequences;

namespace KatLang;

/// <summary>
/// Dot-call evaluation: sequence-pipeline recognition, ordinary lexical receiver injection, and structural-first dot-call dispatch (the "DotCall evaluation" section).
/// Part of the <see cref="Evaluator"/> partial class; the central state, lookup and open resolution,
/// the built-in prelude, and the run entry points remain in <c>Evaluator.cs</c>.
/// </summary>
public static partial class Evaluator
{
    // ── DotCall evaluation ────────────────────────────────────────────────

    /// <summary>
    /// Evaluates dotCall <c>a.f</c> / <c>a.f(args)</c> with plain Result
    /// output. This is the value projection of
    /// <see cref="EvalDotCallCounted"/>: the counted twin owns the whole
    /// dot-call dispatch (sequence-pipeline hook, receiver resolution,
    /// value-based intrinsics, structural property precedence and exposure,
    /// conditional dispatch, and lexical fallback with receiver injection),
    /// and the non-counted path only discards the emitted-count metadata —
    /// mirroring Lean, where <c>evalDotCall</c> projects
    /// <c>evalDotCallCounted</c>.
    /// Lean: evalDotCall.
    /// </summary>
    private static EvalResult<Result> EvalDotCall(
        Expr.DotCall dotCall,
        EvalCtx ctx,
        ValEnv valEnv)
        => ProjectCountedValue(EvalDotCallCounted(dotCall, ctx, valEnv));

    /// <summary>
    /// Assemble the argument bundle for extension dot-call fallback: DOT-CALL
    /// PASSES A VALUE — <c>receiver.F(C, D)</c> is exactly the bundle of the
    /// written call <c>F(receiver, C, D)</c>, the ORIGINAL receiver expression
    /// as the ordinary first argument slot followed by the written extra
    /// arguments. Assembly is independent of the resolved callee: the receiver
    /// is never pre-expanded, never unwrapped, never given a supply of its
    /// own, and no parameter shape is inspected; a spread receiver is the
    /// ordinary spread slot <c>F(R*, …)</c>.
    /// Lean: <c>prepareLexicalDotCallArgs</c> (laws
    /// <c>dot_receiver_is_ordinary_leading_argument</c>,
    /// <c>spread_dot_receiver_is_ordinary_spread_argument</c>).
    /// </summary>
    private static OutputBundle BuildLexicalReceiverCallArgs(
        Expr receiver,
        OutputBundle? extraArgs)
    {
        var outputExprs = new Expr[1 + (extraArgs?.Count ?? 0)];
        outputExprs[0] = receiver;
        if (extraArgs is not null)
        {
            for (var i = 0; i < extraArgs.Count; i++)
                outputExprs[i + 1] = extraArgs[i];
        }

        // outputExprs is this call's exclusively owned fresh array, so
        // ownership transfers without a snapshot copy.
        return OutputBundle.TakeOwnership(outputExprs);
    }

    /// <summary>
    /// The production allocation-free sequence-pipeline gate shared by the two expression-position
    /// dispatch sites (<see cref="EvalCallCountedExpr"/> and
    /// <see cref="EvalDotCallCounted"/>). PERFORMANCE ORDERING IS LOAD-BEARING:
    /// recognition is intentionally performed BEFORE entering
    /// <see cref="TryEvaluateRecognizedSequencePipeline"/>, the separate helper that
    /// contains the run-specific captured delegates. This helper boundary makes it
    /// structurally impossible for the C# compiler to hoist their display-class
    /// allocation onto an ordinary miss path; allocation freedom does not depend on
    /// current JIT escape analysis. (An explicitly attached internal diagnostics
    /// collector may allocate its own records.) A fusion-disabled run with no diagnostics attached
    /// skips even recognition: nothing recognition could do there is observable
    /// (recognition charges no budget, and <see cref="SequencePipelineDiagnostics"/> is
    /// an internal harness channel that production runs never attach). Pinned by
    /// <c>SequencePipelineDispatchTests</c> and the dispatch benchmarks.
    /// </summary>
    private static bool TryEvaluateSequencePipeline(
        SequencePipelineInvocation invocation,
        EvalCtx ctx,
        ValEnv valEnv,
        out EvalResult<CountedResult> result)
    {
        result = default;
        var diagnostics = ctx.SequenceDiagnostics;

        if (!ctx.EnableSequencePipelineOptimization && diagnostics is null)
            return false;

        if (!SequencePipelineOptimizer.TryRecognize(
            invocation,
            ctx.EnableSequencePipelineOptimization,
            diagnostics,
            out var syntax))
            return false;

        return TryEvaluateRecognizedSequencePipeline(
            syntax,
            invocation,
            ctx,
            valEnv,
            diagnostics,
            out result);
    }

    /// <summary>
    /// The closure-bearing half of the sequence-pipeline dispatch. This method is
    /// entered only after the allocation-free gate recognized an enabled candidate,
    /// so its one display class and five capturing delegates are candidate-only by
    /// source structure, independently of compiler/JIT allocation sinking.
    /// </summary>
    private static bool TryEvaluateRecognizedSequencePipeline(
        FilterCountPipelineSyntax syntax,
        SequencePipelineInvocation invocation,
        EvalCtx ctx,
        ValEnv valEnv,
        SequencePipelineDiagnostics? diagnostics,
        out EvalResult<CountedResult> result)
    {
        ctx.Observations?.RecordSequencePipelineServiceConstruction();
        var services = new SequencePipelineEvaluationServices(
            GetDotCallLexicalBuiltinFallbackReason: (stageDotCall, expectedBuiltin) =>
                GetDotCallLexicalBuiltinFallbackReason(stageDotCall, expectedBuiltin, ctx),
            EvaluateDotReceiverIterationItems: receiver => EvaluateDotReceiverIterationItemsForSequenceOptimizer(receiver, ctx, valEnv),
            // The resolved callee of these arguments is the recognized `filter` stage (per-site retention).
            ResolveArgumentAlgorithms: args => ResolveArgAlgsWithSequenceSpread(args, ctx, valEnv, FilterCallee),
            // Recognition resolves CALLEES (`filter` in `count(filter(…))`, `range` in its source),
            // so it reads the ONE callee identity the generic call reads (DOT-09) — through a
            // NON-INITIATING observation (META-S3-0b): an identity that needs a runtime step is
            // unknown here, so recognition declines and the generic path runs.
            ResolveAlgorithm: expr => PeekResolve(ctx, (expr, ctx), static state => ResolveCallee(state.expr, state.ctx))
                ?? new EvalError.NotAnAlgorithm(RecognitionNeedsRuntimeStepDescription),
            EvaluateRangeCallArguments: (function, args, callSpan) => EvaluateRangeCallArgumentsForSequenceOptimizer(function, args, callSpan, ctx, valEnv));

        if (!SequencePipelineOptimizer.TryExecuteRecognized(
            syntax,
            invocation,
            services,
            ctx,
            valEnv,
            diagnostics,
            out result))
            return false;

        // A fused pipeline is a builtin application: a missing output escaping it is an
        // argument's or a callback's, NESTED exactly as at the generic builtin dispatch (Q-36).
        result = NestMissingOutput(result);
        return true;
    }

    /// <summary>
    /// Semantic dot-receiver item collection shared with the sequence optimizer.
    /// DOT-CALL PASSES A VALUE: the receiver of <c>R.filter(P)</c> is the
    /// builtin's ordinary <c>collection</c> argument — exactly the first written
    /// argument of <c>filter(R, P)</c> — so it is resolved and demanded through
    /// the ONE builtin argument funnel the generic path uses
    /// (<see cref="ResolveArgAlgsWithSequenceSpread"/> +
    /// <see cref="BuildCallableCallItems"/> +
    /// <see cref="BindSequenceBuiltinCollectionValue"/>, which demands the one item as
    /// <c>filter</c>'s VALUE slot <c>collection</c>): a named property is
    /// read through its ordinary property access (the run cache), a parameterized
    /// receiver is the collection-argument demand rejection, and the bound value opens
    /// through the shared post-binding collection view. The fused and generic
    /// strategies therefore evaluate, charge, and reject the receiver identically.
    /// <para>The items are the generic binding's own view (<see cref="CollectionIterationItems"/>):
    /// each viewed item with emitted count 1, read on demand. Implementation-only (November
    /// 2026): the adapter copied them into a <c>List&lt;CountedResult&gt;</c> counted by
    /// <c>ValueCount()</c>, a 1.6 MB large-object-heap array per 100,000-item receiver. The count
    /// was never observable: the fused executor reads only the number of items and hands each
    /// item to <see cref="EvalFilterPredicateTruth"/>, whose callback item is re-counted from its
    /// value (<c>CountedSequenceCallbackItem</c>).</para>
    /// </summary>
    private static EvalResult<IReadOnlyList<CountedResult>> EvaluateDotReceiverIterationItemsForSequenceOptimizer(
        Expr receiver,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        var receiverArgsR = ResolveArgAlgsWithSequenceSpread(OutputBundle.TakeOwnership([receiver]), ctx, valEnv, FilterCallee);
        if (receiverArgsR.IsError)
            return receiverArgsR.Error;

        var items = BuildCallableCallItems(receiverArgsR.Value);

        // A spread receiver never reaches this adapter (the optimizer declines it),
        // so the receiver is exactly one call item — the collection argument.
        if (items.Count != 1)
            return new EvalError.ArityMismatch(1, items.Count);

        var collectionValueR = BindSequenceBuiltinCollectionValue(items[0], ctx);
        if (collectionValueR.IsError)
            return collectionValueR.Error;
        if (IsArgumentView(collectionValueR.Value))
            return ArgumentViewUnsupported(BuiltinId.@filter);
        // A receiver evaluated on demand (issue #204) is read position by position by the fused
        // executor, as the generic filter stage's scan reads it; nothing is read here.
        if (collectionValueR.Value is Result.ListValue { Lazy: { } positions })
            return EvalResult<IReadOnlyList<CountedResult>>.Ok(new LazyIterationItems(positions));

        return EvalResult<IReadOnlyList<CountedResult>>.Ok(
            new CollectionIterationItems(BuiltinCollectionItems(collectionValueR.Value)));
    }

    /// <summary>
    /// Evaluate already-recognized builtin <c>range(...)</c> arguments for the
    /// sequence optimizer while preserving the generic range call diagnostics, and RESERVE
    /// the item slots the generic range call materializes (the per-collection ceiling and
    /// the cumulative materialization budget alike, with the generic range's limit-error
    /// span) without building the list: the cumulative budget is charged exactly as the
    /// generic composition charges it, so a configured <see cref="EvaluationLimits.MaxMaterializedItems"/>
    /// needs no strategy of its own (Q-09b).
    /// </summary>
    private static EvalResult<InclusiveRange> EvaluateRangeCallArgumentsForSequenceOptimizer(
        Expr function,
        OutputBundle args,
        SourceSpan? callSpan,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        // Range arguments use the same supply cells as an ordinary range call. No
        // hidden argument wrapper introduces a language invocation level.
        var rangeR = WithSpan(callSpan, WithCallCtx(CallDiagnosticName.FromExpression(function),
            ctx, EvalBuiltinRangeCallArguments(args, ctx, valEnv)));
        if (rangeR.IsError) return rangeR;
        // The generic range call reserves its list right here (BuildInclusiveRangeChecked),
        // after its bounds; a refusal is unspanned there until the range call's own boundary
        // positions it, which is the span attached here.
        return ctx.Budget.TryReserveCollection(CountInclusiveRangeValues(rangeR.Value)) is { } limitError
            ? AtSpanIfMissing(limitError, callSpan) : rangeR;
    }

    private static EvalResult<InclusiveRange> EvalBuiltinRangeCallArguments(
        OutputBundle args,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        var argAlgsR = ResolveArgAlgsWithSequenceSpread(args, ctx, valEnv, RangeCallee);
        if (argAlgsR.IsError) return argAlgsR.Error;

        return EvalBuiltinRangeArguments(argAlgsR.Value);
    }

    /// <summary>
    /// Non-Resolve lexical-fallback dispatch: resolve the dot edge's STORED
    /// fallback identity (normally <see cref="Expr.Param"/>; an invalid
    /// host-built expression follows its ordinary <c>ResolveAlg</c> behavior)
    /// and call with
    /// the receiver as the ordinary leading argument (dot-call passes a
    /// value). This is pure consumption
    /// of the front-end's Param-vs-Resolve decision — no runtime environment
    /// is probed to reconstruct it. Kept out of
    /// <see cref="CallLexicalWithReceiverCounted"/> so its temporaries never
    /// enlarge that recursive frame (native stack-margin calibration).
    /// </summary>
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static EvalResult<CountedResult> CallLexicalFallbackCalleeWithReceiverCounted(
        Expr.DotCall dotCall,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        var calleeR = ResolveAlg(dotCall.EffectiveLexicalFallback, ctx);
        if (calleeR.IsError) return calleeR.Error;
        return EvalResolvedCallCounted(
            calleeR.Value,
            BuildLexicalReceiverCallArgs(dotCall.Target, dotCall.Args),
            ctx,
            valEnv,
            CallDiagnosticName.FromKnown(dotCall.Name));
    }

    /// <summary>
    /// Check whether a dot call would fall through to a specific lexical
    /// builtin after structural shadowing rules are applied. The elaborated
    /// dot-edge facts are CONSUMED from the node: a non-Resolve
    /// (parameter-bound) fallback never dispatches through the dotted
    /// sequence-builtin view, so fusion must fall back to the generic path
    /// for those edges — no runtime environment is probed.
    /// </summary>
    private static string? GetDotCallLexicalBuiltinFallbackReason(
        Expr.DotCall dotCall,
        BuiltinId expectedBuiltin,
        EvalCtx ctx)
    {
        var name = dotCall.Name;
        if (dotCall.EffectiveLexicalFallback is not Expr.Resolve(var fallbackName))
            return $"{name} is bound as a parameter in the calling context";

        // Receiver navigation through a NON-INITIATING observation (META-S3-0b): recognition
        // never starts a runtime projection to learn an identity.
        if (PeekResolve(ctx, (dotCall.Target, ctx), static state => ResolveDotReceiver(state.Target, state.ctx, out _)) is not { } targetResult)
            return $"{name} receiver identity needs a runtime projection";
        if (targetResult.IsOk)
        {
            if (LookupPropBinding(targetResult.Value, name, ctx.Budget) is not null)
                return $"{name} is shadowed by a structural property";

            if (targetResult.Value.DefinesConditionalBranchProperty(name))
                return $"{name} is shadowed by a conditional structural property";
        }
        else if (!IsAbsentIdentity(targetResult.Error))
        {
            return $"{name} receiver resolution failed";
        }

        // Non-initiating too (META-S3-2): the fallback name may be a runtime-target alias.
        if (PeekResolve(ctx, (fallbackName, ctx), static state => ResolveNamedAlgorithm(state.fallbackName, span: null, state.ctx)) is not { } calleeR)
            return $"{name} fallback identity needs a runtime projection";
        if (calleeR.IsError
            || calleeR.Value is not Algorithm.Builtin(var builtin)
            || builtin != expectedBuiltin)
        {
            return $"{name} does not resolve to builtin";
        }

        return null;
    }

    /// <summary>
    /// Resolve a dot edge's RECEIVER in algorithm position — the structural
    /// half of the ordinary DotCall law applied at EVERY level of a chain.
    /// Every receiver shape resolves through canonical <see cref="ResolveAlg"/>
    /// except an argumentless dot edge <c>X.M</c>, which NAVIGATES: when
    /// <c>X</c> (resolved the same way, recursively) is an algorithm that
    /// declares <c>M</c> (any visibility; selection never depends on exposure),
    /// the receiver IS that member algorithm wired to <c>X</c> — so
    /// <c>Lib.Sub.Q</c> reads <c>Sub</c>'s own <c>Q</c> before any lexical
    /// <c>Q(x)</c> is considered, exactly as <c>Lib.Q</c> reads <c>Lib</c>'s.
    /// A member named <c>string</c> is navigated like any member (Q-17 S-C:
    /// <c>Obj.string.Q</c> reads the declared <c>string</c>'s own <c>Q</c>).
    /// A declared <c>M</c> that is inaccessible from the site (a local-only
    /// member outside its owner's activation), or one defined only inside
    /// conditional branches, is the same structural error that evaluating
    /// <c>X.M</c> itself reports — never a fallback. When <c>X</c> does not
    /// declare <c>M</c> (or is not an algorithm at all), the edge is an ordinary
    /// dot RESULT — its lexical fallback's value, or, for <c>string</c>, the
    /// intrinsic's text — and resolves to <see cref="ResolveAlg"/>'s memberless
    /// wrapper, the internal carrier of that VALUE, so the chain continues by
    /// value (<c>3.A.B</c> stays <c>B(A(3))</c>). An argument-bearing edge
    /// is a call, hence a value, and never navigates; a capture receiver keeps
    /// suppressing structural identity (<c>(A, B).V</c> and <c>(A*).V</c> fall
    /// back — a redundant group never reaches the evaluator, so <c>(Obj).V</c>
    /// and <c>(Lib.Sub).Q</c> are simply <c>Obj.V</c> and <c>Lib.Sub.Q</c>:
    /// parentheses group syntax and never change which receiver is navigated).
    /// <para>The resolution is identity navigation only: no intermediate edge
    /// is evaluated, so a parameterized or output-less container navigates
    /// exactly as it does at the first level (<c>F.Q</c> works while <c>F</c>
    /// alone is an arity or missing-output error), and the recursion is bounded
    /// by the structural depth preflight like the dot-chain evaluation it
    /// mirrors. A dot expression's CALLABLE identity is read from this
    /// navigation by <see cref="ProjectDotPathCallable"/> alone.
    /// <paramref name="isStructuralMember"/> reports whether the receiver was
    /// reached by navigation, i.e. is a name-resolved property algorithm rather
    /// than a written value shape (the <c>.string</c> intrinsic uses it to
    /// select the depth-charged value-demand funnel exactly as for a bare
    /// <see cref="Expr.Resolve"/> receiver).</para>
    /// An alias step's <c>.Algorithm</c> route decision navigates the same receiver on its chase's own
    /// stack (<see cref="AliasChaseMachine.NavigateRoute"/>, its lock-step mirror). Lean:
    /// <c>resolveDotReceiver</c> (and <c>aliasRouteIsIntrinsicWith</c> for a route decision).
    /// </summary>
    private static EvalResult<Algorithm> ResolveDotReceiver(
        Expr target, EvalCtx ctx, out bool isStructuralMember)
    {
        isStructuralMember = false;
        if (target is not Expr.DotCall { Args: null } edge)
            return ResolveReceiverHead(target, ctx);

        // Host-stack backstop, one per chain link (Q-09a): the navigation recurses once per
        // argumentless edge, and evaluation of a deferred branch can reach it deep on the
        // evaluator's stack, so the shape bound alone cannot prevent stack exhaustion.
        if (!RuntimeHelpers.TryEnsureSufficientExecutionStack())
            return new EvalError.EvaluationStackExhausted();

        var receiverResult = ResolveDotReceiver(edge.Target, ctx, out _);
        if (receiverResult.IsError)
        {
            return IsAbsentIdentity(receiverResult.Error)
                ? ResolveAlg(target, ctx)
                : receiverResult.Error;
        }

        var receiver = receiverResult.Value;
        var member = LookupPropBinding(receiver, edge.Name, ctx.Budget);
        if (member is not null)
        {
            if (!IsAccessibleFrom(member, receiver, ctx, out var detachedOwner))
                return LocalOnlyPropertyError(OpenExprName(edge.Target), member, detachedOwnerSerial: detachedOwner) with { Span = edge.Span };

            var wired = ChildOfInContext(receiver, member.Value, ctx);
            if (wired is Algorithm.Alias)
                return NavigatedAliasMemberStructure(target, wired, ctx, out isStructuralMember);
            isStructuralMember = true;
            return EvalResult<Algorithm>.Ok(wired);
        }

        if (receiver.DefinesConditionalBranchProperty(edge.Name))
            return new EvalError.LocalOnlyProperty(OpenExprName(edge.Target), edge.Name, PropertyExposure.LocalOnlyConditionalAlgorithm)
            { Span = edge.Span };

        return ResolveAlg(target, ctx);
    }

    /// <summary>
    /// A navigated member that is an ALIAS, read through its STRUCTURE (M4★ whole-algorithm transport;
    /// Lean: the member arm of <c>resolveDotReceiver?</c>): a transparent reference navigates its target,
    /// a structural carrier is itself (its own members only), and a value-only runtime reference has no
    /// structure — the edge is an ordinary dot result (<see cref="ResolveAlg"/>'s carrier of its VALUE),
    /// no structural member. Out of line, so the receiver recursion keeps its frame.
    /// </summary>
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static EvalResult<Algorithm> NavigatedAliasMemberStructure(
        Expr target, Algorithm wired, EvalCtx ctx, out bool isStructuralMember)
    {
        isStructuralMember = false;
        var structure = ResolveAliasStructure((Algorithm.Alias)wired, ctx, binding: null);
        if (structure.IsError)
            return AtSpanIfMissing(structure.Error, target.Span);
        if (structure.Value is not { } member)
            return ResolveAlg(target, ctx);
        isStructuralMember = true;
        return EvalResult<Algorithm>.Ok(member);
    }

    /// <summary>
    /// THE ONE CALLABLE PROJECTION of a dot expression (DOT-09; NEED-06 for a supplied
    /// argument, Q-18 C-B3 for a callee): a dot expression carries ONE callable identity in
    /// every algorithm-capable position — supplied, forwarded, callback, loop step and
    /// callee alike. An ARGUMENTLESS path whose every edge selects a DECLARED structural
    /// member (<see cref="ResolveDotReceiver"/>'s navigation, accessibility checked after
    /// selection) is its member's own algorithm read through its STRUCTURE (M4★: a member that is
    /// a transparent reference is its target, a carrier itself — whole-algorithm transport); every
    /// other dot expression — an argument-bearing edge (a call), an edge whose receiver lacks the
    /// member (the extension call's or the <c>.string</c> intrinsic's VALUE), a value-only runtime
    /// member, a value receiver — is a calculation value with NO callable identity (<c>null</c>; the
    /// result-value boundary). Identity only: nothing is evaluated and no VALUE is demanded. A
    /// structural failure on the path (<c>LocalOnlyProperty</c>) is the projection's own error; a
    /// receiver that is simply not an algorithm is no identity. Lean: <c>projectNeedStructuralMember</c>
    /// followed by <c>resolveAliasStructure</c>.
    /// </summary>
    private static EvalResult<Algorithm?> ProjectDotPathCallable(Expr.DotCall edge, EvalCtx ctx)
    {
        if (edge.Args is not null)
            return EvalResult<Algorithm?>.Ok(null);

        var member = ResolveDotReceiver(edge, ctx, out var isStructuralMember);
        if (member.IsError)
            return IsLiftableError(member.Error) ? EvalResult<Algorithm?>.Ok(null) : member.Error;
        return isStructuralMember ? EvalResult<Algorithm?>.Ok(member.Value) : EvalResult<Algorithm?>.Ok(null);
    }

    /// <summary>
    /// A zero-argument structural member read's outcome (<c>R.n</c>, DOT-01), a bare missing output
    /// marked as the SELECTED MEMBER's own (<see cref="EvalError.MissingOutput.IsSelectedMemberOutput"/>)
    /// so the renderer names the member reference — <c>Obj.string</c> for a declared member named
    /// <c>string</c> (Q-17 S-C) — never the receiver the <c>.string</c> intrinsic would blame.
    /// Diagnostic-only: kind, payload and equality are unchanged.
    /// </summary>
    private static EvalResult<CountedResult> MarkSelectedMemberOutput(EvalResult<CountedResult> result)
        => result.IsError && result.Error is EvalError.MissingOutput missing
            ? missing with { IsSelectedMemberOutput = true }
            : result;

    /// <summary>
    /// An explicit selected-member call can also return a bare NESTED missing output. Retain that
    /// route so a declared member named <c>string</c> cannot be mistaken for the intrinsic and blame
    /// its receiver. Mark only failures that have no own blame: existing own-case invocation wording
    /// stays unchanged, including the historical receiver wording of an own <c>Obj.string()</c>.
    /// No origin, span or evaluation changes; ordinary, async and planned member routes share this.
    /// </summary>
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static EvalResult<CountedResult> MarkNestedMemberInvocationOutput(EvalResult<CountedResult> result)
        => result.IsError && result.Error is EvalError.MissingOutput missing && !IsOwnForBlame(missing)
            ? MarkSelectedMemberOutput(result)
            : result;

    /// <summary>
    /// The <c>.string</c> intrinsic is a ZERO-parameter member. A written argument list is
    /// formed exactly like every call's supply (<see cref="FormNeedSupply"/>: explicit
    /// spreads are opened, every other slot stays a suspended need cell) and then rejected
    /// by its cardinality before any argument, or the receiver, is demanded — the same
    /// outcome as <c>Obj.V(1)</c> for a declared zero-parameter member — so a written bundle
    /// is never silently dropped; an EMPTY written list (<c>x.string()</c>), or one whose
    /// spreads supply no item, stays the intrinsic, as <c>A()</c> stays a call of <c>A</c>.
    /// Returns <c>null</c> when the intrinsic may proceed. Lean:
    /// <c>rejectDotStringIntrinsicArguments</c>.
    /// </summary>
    private static EvalError? RejectDotStringIntrinsicArguments(
        OutputBundle? argsOpt,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        if (argsOpt is null)
            return null;

        var inputsR = FormNeedSupply(argsOpt, ctx, valEnv, asynchronous: false).GetAwaiter().GetResult();
        if (inputsR.IsError)
            return inputsR.Error;

        return inputsR.Value.Count == 0 ? null : new EvalError.ArityMismatch(0, inputsR.Value.Count);
    }

    /// <summary>
    /// What a dot edge <c>target.name</c> selects (META-S3-4; Lean: <c>DotSelection</c> / <c>DotMiss</c>):
    /// a declared member, or — on a structural miss — one of the receiver intrinsics (<c>string</c>,
    /// DOT-08; <c>Invoke</c>, S1; <c>Arguments</c>, S2; <c>Algorithm</c>, CR-14) or the extension call
    /// through the edge's lexical fallback (DOT-03).
    /// </summary>
    internal enum DotEdgeRoute : byte
    {
        Member,
        StringIntrinsic,
        InvokeIntrinsic,
        ArgumentsIntrinsic,
        AlgorithmIntrinsic,
        Extension,
    }

    /// <summary>
    /// THE dot-edge route decision (META-S3-4; Lean: <c>selectDotEdge</c>), over the receiver's already
    /// resolved typed identity (<paramref name="receiver"/> <c>null</c> = a value receiver): ONE structural
    /// lookup, member-first whatever the member's spelling (Q-17 S-C); the selected member's accessibility
    /// from the site is judged AFTER selection (K1-08); a member declared only in conditional branches is
    /// the local-only error, never a miss; only a structural miss takes the miss route, decided by
    /// spelling. It evaluates nothing and allocates nothing on a successful selection. Ordinary dot
    /// evaluation (<see cref="EvalDotCallCounted"/> and its async twin), the <c>.Algorithm</c> route fact
    /// (<see cref="IsAlgorithmIntrinsicRoute"/>) and an invocation plan's route (<see cref="ComputePlanRoute"/>)
    /// all decide through it; returns the selection failure, or <c>null</c>. A selection that is CONSUMED
    /// records its admitted local-only member as an input read of the retained cell whose computation makes
    /// it (<see cref="IsAccessibleFrom"/>, ledger R-1); the <c>.Algorithm</c> route fact only CLASSIFIES — it
    /// passes <paramref name="noteAdmission"/> <c>false</c>, so the same lookup and access check decide the
    /// route and nothing is recorded, and the member branch it chooses records the access where the member is
    /// consumed (Lean: <c>selectDotEdge</c> is pure; the route facts drop <c>DotSelection.member</c>'s evidence).
    /// </summary>
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static EvalError? SelectDotEdge(
        Expr.DotCall dotCall, Algorithm? receiver, EvalCtx ctx, out DotEdgeRoute route, out Property? member,
        bool noteAdmission = true)
    {
        var error = SelectDotRoute(dotCall, receiver, ctx, out route, out member);
        if (member is null) return error;
        var refusal = CheckDotMemberAccess(dotCall, receiver!, member, ctx, noteAdmission);
        if (refusal is not null) member = null;
        return refusal;
    }

    private static EvalError? CheckDotMemberAccess(Expr.DotCall dotCall, Algorithm receiver, Property member,
        EvalCtx ctx, bool noteAdmission)
        => IsAccessibleFrom(member, receiver, ctx, out var detachedOwner, noteAdmission)
            ? null : LocalOnlyPropertyError(OpenExprName(dotCall.Target), member, detachedOwnerSerial: detachedOwner);

    /// <summary>
    /// THE SELECTION A SUPPLY DEPENDS ON (owner decision C2-1, 2026-12-10; Lean <c>selectDotRoute</c>):
    /// <see cref="SelectDotEdge"/>'s member-first decision over the receiver's already resolved identity
    /// (<paramref name="receiver"/> <c>null</c> = a value receiver) WITHOUT the member admission — a declared member is
    /// the member route whatever its accessibility, whose access is checked when the edge is used; a member declared only
    /// in conditional branches stays the local-only error (never a miss); only a structural miss takes the miss route. It
    /// evaluates, records and allocates nothing. A loop setup decides a dotted step's bundle through it
    /// (<see cref="SelectLoopRoute"/>).
    /// </summary>
    private static EvalError? SelectDotRoute(Expr.DotCall dotCall, Algorithm? receiver, EvalCtx ctx,
        out DotEdgeRoute route, out Property? member)
    {
        member = null;
        if (receiver is not null)
        {
            member = LookupPropBinding(receiver, dotCall.Name, ctx.Budget);
            if (member is not null)
            {
                route = DotEdgeRoute.Member;
                return null;
            }
            if (receiver.DefinesConditionalBranchProperty(dotCall.Name))
            {
                route = DotEdgeRoute.Member;
                return new EvalError.LocalOnlyProperty(OpenExprName(dotCall.Target), dotCall.Name, PropertyExposure.LocalOnlyConditionalAlgorithm);
            }
        }
        route = DotMissRoute(dotCall);
        return null;
    }

    /// <summary>The miss route of a dot edge, by spelling (Lean: <c>DotMiss.ofName</c>).</summary>
    private static DotEdgeRoute DotMissRoute(Expr.DotCall dotCall)
        => dotCall.UsesOrdinaryDotStringIntrinsic() ? DotEdgeRoute.StringIntrinsic
            : dotCall.UsesDotInvokeIntrinsic() ? DotEdgeRoute.InvokeIntrinsic
            : dotCall.UsesDotArgumentsIntrinsic() ? DotEdgeRoute.ArgumentsIntrinsic
            : dotCall.UsesDotAlgorithmIntrinsic() ? DotEdgeRoute.AlgorithmIntrinsic
            : DotEdgeRoute.Extension;

    /// <summary>
    /// Counted dotCall evaluation — the CANONICAL owner of dot-call dispatch
    /// (<see cref="EvalDotCall"/> is its value projection).
    /// The ROUTE is decided first, member-first at every edge (DOT-01; Q-17 S-C):
    /// 0. Receiver resolution through <see cref="ResolveDotReceiver"/>: a
    ///    chained receiver navigates its declared structural members (each
    ///    selected member then checked for accessibility), so the
    ///    property-first rule below holds at every level of <c>A.B.C.D</c>
    /// 1. ONE structural lookup of the member on the resolved receiver — a member
    ///    named <c>string</c> included:
    ///    - selected → accessibility checked AFTER selection (K1-08), an alias
    ///      member read or called as its target;
    ///    - No args → the zero-argument value demand (a 0-param member is a
    ///      cached value access; a parameterized one the arity rejection);
    ///    - Has args → delegate to <see cref="EvalResolvedCallCounted"/>
    ///      (dual-view binding, no receiver injection)
    /// 2. A member declared only in conditional branches → <c>LocalOnlyProperty</c>
    ///    (an error, never a miss route).
    /// 3. A STRUCTURAL MISS takes the edge's miss route:
    ///    - spelled <c>string</c> → the number-to-text intrinsic (DOT-08): the
    ///      receiver's VALUE converted; a lexical <c>string</c> is never consulted;
    ///    - spelled <c>Invoke</c>, <c>Arguments</c> or <c>Algorithm</c> → the call-reference
    ///      intrinsics (CallReference S1/S2, META-S3-1), which read the receiver's VALUE;
    ///    - otherwise → extension fallback (<see cref="CallLexicalWithReceiverCounted"/>):
    ///      DOT-CALL PASSES A VALUE — <c>a.f(args)</c> is exactly the call
    ///      <c>f(a, args)</c>, the receiver being the ordinary first argument slot
    ///      (never a supply of its own; only the spread receiver <c>a*.f</c>, lowered
    ///      by the parser to <c>f(a*)</c>, opens a boundary).
    ///    Dot resolution therefore has three classes — structural member access (1),
    ///    the intrinsics and extension fallback (3) — and only the
    ///    extension call injects the receiver.
    /// When receiver resolution returns notAnAlgorithm (a value receiver, e.g. a numeric
    /// literal), there is no member to select: the miss route applies directly.
    /// (The graced sources <c>a~.f</c> / <c>a.~f</c> arrive here as the SAME
    /// node as <c>a.f</c>: Grace is a front-end parameter-order annotation that
    /// elaboration consumes, so this method — and every diagnostic it produces
    /// — cannot tell the sources apart.)
    /// Lean: <c>evalDotCallCounted</c>.
    /// </summary>
    private static EvalResult<CountedResult> EvalDotCallCounted(
        Expr.DotCall dotCall,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        if (TryEvaluateSequencePipeline(
            SequencePipelineInvocation.DotCall(dotCall),
            ctx,
            valEnv,
            out var sequencePipelineR))
            return sequencePipelineR;

        var target = dotCall.Target;
        var name = dotCall.Name;
        var argsOpt = dotCall.Args;

        var targetResult = ResolveDotReceiver(target, ctx, out var receiverIsStructuralMember);
        if (targetResult.IsError && !IsAbsentIdentity(targetResult.Error))
            return targetResult.Error;
        // A value receiver (absent identity) declares no member: the selection is its miss route.
        var targetAlg = targetResult.IsError ? null : targetResult.Value;

        // ONE structural lookup decides the route, whatever the member's spelling (SelectDotEdge, the
        // decision an invocation plan's route shares): a declared member wins (a member named `string`
        // included — Q-17 S-C), then a branch-only member is the local-only error, and only a
        // structural MISS takes the miss route below.
        if (SelectDotEdge(dotCall, targetAlg, ctx, out var route, out var prop) is { } selectionError)
            return selectionError;

        if (route == DotEdgeRoute.Member)
        {
            var wired = ChildOfInContext(targetAlg!, prop!.Value, ctx);
            if (wired is Algorithm.Alias)
                return MarkNestedMemberInvocationOutput(EvalAliasMemberCounted(targetAlg!, prop, wired, argsOpt, name, ctx, valEnv));
            // A structurally navigated member read with NO argument list is an ordinary
            // zero-argument value demand: the ONE structural member read decides it.
            if (argsOpt is null)
                return EvalStructuralMemberRead(targetAlg!, prop, wired, name, ctx, valEnv);

            // CACHE-PUB-1: a possibly zero-supply member call names the selected member binding.
            if (MayFormZeroSupply(argsOpt) && TakesOriginDispatch(wired))
                return MarkNestedMemberInvocationOutput(EvalBoundMemberCallCounted(targetAlg!, prop, wired, argsOpt, name, ctx, valEnv));

            return MarkNestedMemberInvocationOutput(EvalResolvedCallCounted(
                wired,
                argsOpt,
                ctx,
                valEnv,
                CallDiagnosticName.FromKnown(name)));
        }

        // A structural miss: `string` is the number-to-text intrinsic (DOT-08) — it takes the
        // extension call's place, so a lexical `string` is never consulted — `Invoke`, `Arguments`
        // and `Algorithm` are the call-reference intrinsics (S1, S2, META-S3-1), and every other
        // member is the extension call `name(target, args)` (DOT-03). A value receiver reads its
        // ordinary value; an algorithm receiver is read as the `.string` intrinsic reads it.
        switch (route)
        {
            case DotEdgeRoute.StringIntrinsic:
            {
                if (RejectDotStringIntrinsicArguments(argsOpt, ctx, valEnv) is { } arityRejection)
                    return arityRejection;
                EvalResult<Result> val;
                if (targetAlg is null)
                    val = NestMissingOutput(Eval(target, ctx, valEnv));
                else if (targetAlg is Algorithm.Alias)
                    return EvalAliasDotStringCounted(target, targetAlg, receiverIsStructuralMember, ctx, valEnv);
                else
                    val = NestMissingOutput(EvalDotStringReceiverAlgOutput(target, targetAlg, receiverIsStructuralMember, ctx, valEnv));
                if (val.IsError) return val.Error;
                var outR = ResultToString(ctx, val.Value);
                if (outR.IsError) return outR.Error;
                return EvalResult<CountedResult>.Ok(new CountedResult(outR.Value, outR.Value.ValueCount()));
            }
            case DotEdgeRoute.InvokeIntrinsic:
                return targetAlg is null
                    ? EvalDotInvokeValueReceiverCounted(dotCall, ctx, valEnv)
                    : EvalDotInvokeIntrinsicCounted(dotCall, targetAlg, receiverIsStructuralMember, ctx, valEnv);
            case DotEdgeRoute.ArgumentsIntrinsic:
                return targetAlg is null
                    ? EvalDotArgumentsValueReceiverCounted(dotCall, ctx, valEnv)
                    : EvalDotArgumentsIntrinsicCounted(dotCall, targetAlg, receiverIsStructuralMember, ctx, valEnv);
            case DotEdgeRoute.AlgorithmIntrinsic:
                return targetAlg is null
                    ? EvalDotAlgorithmValueReceiverCounted(dotCall, ctx, valEnv)
                    : EvalDotAlgorithmIntrinsicCounted(dotCall, targetAlg, receiverIsStructuralMember, ctx, valEnv);
            default:
                return CallLexicalWithReceiverCounted(dotCall, ctx, valEnv);
        }
    }

    /// <summary>
    /// The route fact of the <c>Arguments</c> intrinsic (CallReference S2), decided before the receiver is
    /// demanded: the argument view is a PROPERTY of a call reference, so any written argument list —
    /// <c>R.Arguments()</c> included — is refused, nothing formed or demanded, and the view is never
    /// executed. Lean: <c>rejectArgumentsIntrinsicArguments</c>.
    /// </summary>
    private static EvalError? RejectDotArgumentsIntrinsicArguments(OutputBundle? argsOpt)
        => argsOpt is null ? null : new EvalError.IllegalInEval(ArgumentsIsPropertyMessage);

    /// <summary>
    /// The receiver VALUE of a call-reference intrinsic (<c>Invoke</c>, <c>Arguments</c>) on a structural
    /// miss of an algorithm receiver, read EXACTLY as the <c>.string</c> intrinsic reads it — an alias as
    /// its target, the zero-argument demand law, a property through its cache, a parameter through its
    /// cell (<see cref="EvalDotStringReceiverAlgOutput"/>). Lean: the receiver read shared by the
    /// <c>"Invoke"</c> and <c>"Arguments"</c> arms of <c>evalDotCallCounted</c>.
    /// </summary>
    private static EvalResult<Result> EvalDotReferenceIntrinsicReceiver(
        Expr.DotCall dotCall, Algorithm targetAlg, bool receiverIsStructuralMember, EvalCtx ctx, ValEnv valEnv)
    {
        // A receiver that is an alias (a structural carrier) is demanded as its VALUE terminal (OD-E, M4★):
        // judged on the terminal's algorithm, read as the alias (the terminal binding's cached entry).
        Algorithm? demandAlg = null;
        if (targetAlg is Algorithm.Alias alias)
        {
            var terminal = ResolveAliasValueTerminal(alias, ctx);
            if (terminal.IsError) return terminal.Error;
            demandAlg = terminal.Value.Algorithm;
        }
        return NestMissingOutput(EvalDotStringReceiverAlgOutput(dotCall.Target, targetAlg, receiverIsStructuralMember, ctx, valEnv, demandAlg));
    }

    /// <summary>
    /// <c>R.Arguments</c> on a structural miss: the route fact, then the receiver
    /// (<see cref="EvalDotReferenceIntrinsicReceiver"/>), then the reference's ONE argument view
    /// (<see cref="ArgumentsOfCallReferenceValue"/>) — nothing else runs. Lean: the <c>"Arguments"</c> arm
    /// of <c>evalDotCallCounted</c>.
    /// </summary>
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static EvalResult<CountedResult> EvalDotArgumentsIntrinsicCounted(
        Expr.DotCall dotCall, Algorithm targetAlg, bool receiverIsStructuralMember, EvalCtx ctx, ValEnv valEnv)
    {
        if (RejectDotArgumentsIntrinsicArguments(dotCall.Args) is { } rejection)
            return rejection;
        var receiver = EvalDotReferenceIntrinsicReceiver(dotCall, targetAlg, receiverIsStructuralMember, ctx, valEnv);
        return receiver.IsError ? receiver.Error : ArgumentsOfCallReferenceValue(receiver.Value, ctx);
    }

    /// <summary>
    /// <c>x.Arguments</c> whose receiver declares no member (a value receiver, a call result): the route
    /// fact, then the receiver's ordinary value, then its argument view. Lean: the <c>"Arguments"</c> arm
    /// of the value-receiver branch of <c>evalDotCallCounted</c>.
    /// </summary>
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static EvalResult<CountedResult> EvalDotArgumentsValueReceiverCounted(Expr.DotCall dotCall, EvalCtx ctx, ValEnv valEnv)
    {
        if (RejectDotArgumentsIntrinsicArguments(dotCall.Args) is { } rejection)
            return rejection;
        var receiver = NestMissingOutput(Eval(dotCall.Target, ctx, valEnv));
        return receiver.IsError ? receiver.Error : ArgumentsOfCallReferenceValue(receiver.Value, ctx);
    }

    /// <summary>
    /// The argument-list route fact of the <c>Invoke</c> intrinsic (CallReference S1), decided before the
    /// receiver is demanded: <c>R.Invoke</c> without a list is refused — the intrinsic is never a property
    /// read and never executes implicitly — and a written list must supply nothing, formed and rejected
    /// exactly as for <c>.string</c> (<c>R.Invoke(8)</c> is <c>ArityMismatch(0, 1)</c>: S1 has no
    /// replacement arguments). Lean: <c>rejectInvokeIntrinsicArguments</c>.
    /// </summary>
    private static EvalError? RejectDotInvokeIntrinsicArguments(OutputBundle? argsOpt, EvalCtx ctx, ValEnv valEnv)
        => argsOpt is null
            ? new EvalError.IllegalInEval(InvokeRequiresArgumentListMessage)
            : RejectDotStringIntrinsicArguments(argsOpt, ctx, valEnv);

    /// <summary>
    /// <c>R.Invoke()</c> on a structural miss: the route fact, then the receiver
    /// (<see cref="EvalDotReferenceIntrinsicReceiver"/>), then the reference's execution
    /// (<see cref="InvokeCallReferenceValue"/>). Out of line so the recursive dot frame keeps its size.
    /// Lean: the <c>"Invoke"</c> arm of <c>evalDotCallCounted</c>.
    /// </summary>
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static EvalResult<CountedResult> EvalDotInvokeIntrinsicCounted(
        Expr.DotCall dotCall, Algorithm targetAlg, bool receiverIsStructuralMember, EvalCtx ctx, ValEnv valEnv)
    {
        if (RejectDotInvokeIntrinsicArguments(dotCall.Args, ctx, valEnv) is { } rejection)
            return rejection;
        var receiver = EvalDotReferenceIntrinsicReceiver(dotCall, targetAlg, receiverIsStructuralMember, ctx, valEnv);
        return receiver.IsError ? receiver.Error : InvokeCallReferenceValue(receiver.Value, ctx);
    }

    /// <summary>
    /// <c>x.Invoke()</c> whose receiver declares no member (a value receiver, a call result): the route
    /// fact, then the receiver's ordinary value, then the reference's execution. Lean: the
    /// <c>"Invoke"</c> arm of the value-receiver branch of <c>evalDotCallCounted</c>.
    /// </summary>
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static EvalResult<CountedResult> EvalDotInvokeValueReceiverCounted(Expr.DotCall dotCall, EvalCtx ctx, ValEnv valEnv)
    {
        if (RejectDotInvokeIntrinsicArguments(dotCall.Args, ctx, valEnv) is { } rejection)
            return rejection;
        var receiver = NestMissingOutput(Eval(dotCall.Target, ctx, valEnv));
        return receiver.IsError ? receiver.Error : InvokeCallReferenceValue(receiver.Value, ctx);
    }

    /// <summary>
    /// Counted extension-call fallback — the ONE receiver-injection
    /// implementation (the plain dot-call spelling reaches it through
    /// <see cref="EvalDotCallCounted"/> and the value projection).
    /// DOT-CALL PASSES A VALUE (September 2026): <c>R.F(args)</c> resolves the
    /// callee and dispatches exactly <c>F(R, args)</c> — the receiver
    /// expression becomes the ordinary FIRST written argument slot of the ONE
    /// shared call assembly (<see cref="BuildLexicalReceiverCallArgs"/> +
    /// <see cref="EvalResolvedCallCounted"/>), so every callable shape
    /// (builtin, flat, collecting, patterned, clause family) binds, demands,
    /// caches, orders, charges, and rejects the receiver exactly as it would
    /// that written argument: a builtin's <c>collection</c> slot demands a
    /// named receiver through the zero-argument value-demand law like
    /// <c>count(A)</c> does, <c>while</c>/<c>repeat</c> take the receiver as
    /// their step algorithm, a collecting parameter collects the receiver as
    /// one item (<c>(1, 2).Coll</c> is <c>[(1, 2)]</c>, <c>().Coll</c> is
    /// <c>[()]</c>), and only a spread receiver — the fluent <c>R*.F</c> form,
    /// which the parser lowers to <c>F(R*)</c> — opens a boundary. There is no
    /// dotted receiver view, no raw receiver supply, and no builtin-specific
    /// receiver placement.
    /// Lean: <c>callLexicalWithReceiverCounted</c> (the Lean plain path is the
    /// projection <c>evalDotCall</c>, so only the counted helper exists).
    /// </summary>
    private static EvalResult<CountedResult> CallLexicalWithReceiverCounted(
        Expr.DotCall dotCall,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        // The STORED lexical-fallback identity decides the callee channel —
        // the front-end's Param-vs-Resolve decision is CONSUMED here, never
        // reconstructed from runtime environments. A Param fallback (or any
        // non-Resolve host-built expression) resolves through canonical
        // ResolveAlg out of line, so a parameter shadows a same-name builtin
        // exactly as in plain-call position; the dispatch stays out of line so
        // its temporaries never enlarge this recursive dot-chain frame
        // (native stack-margin calibration; see the near-boundary dot-call
        // chain pin in AstStructuralDepthProcessTests).
        if (dotCall.EffectiveLexicalFallback is not Expr.Resolve(var fallbackName))
            return CallLexicalFallbackCalleeWithReceiverCounted(dotCall, ctx, valEnv);

        var calleeR = ResolveNamedAlgorithm(fallbackName, span: null, ctx);
        if (calleeR.IsError) return calleeR.Error;
        return EvalResolvedCallCounted(
            calleeR.Value,
            BuildLexicalReceiverCallArgs(dotCall.Target, dotCall.Args),
            ctx,
            valEnv,
            CallDiagnosticName.FromKnown(fallbackName));
    }
}
