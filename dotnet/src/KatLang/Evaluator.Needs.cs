using KatLang.Optimizations.Loops;
using KatLang.Evaluation;

namespace KatLang;

public static partial class Evaluator
{
    // Indexed, not `foreach`: enumerating the interface boxes an enumerator on every lookup unless
    // the JIT happens to devirtualize and stack-allocate it (PERF-ORD-1). Every environment list has
    // an O(1) indexer; the scan order and first-match rule are unchanged. A WIDE tier the evaluator
    // made — a minted boundary tier or a wide activation's captured cells — answers its owned names
    // through the activation's owned-name index (LookupWideNeed), which gives the scan's first match.
    // A LAYERED tier (a narrow boundary over a wide minted tier) answers from its parts, without
    // building its flat list (LayeredBoundNeedEnv.Find): asked first, because its Count builds it.
    private static NeedCell? LookupNeed(NeedEnv env, string name)
    {
        if (env is LayeredBoundNeedEnv layered)
            return layered.Find(name);
        var count = env.Count;
        if (count >= MinimumIndexedParameterCount)
            return LookupWideNeed(env, name);
        for (var i = 0; i < count; i++)
        {
            var binding = env[i];
            if (binding.Name == name) return binding.Cell;
        }
        return null;
    }

    // LookupNeed of a tier of at least MinimumIndexedParameterCount bindings, out of line. Any other wide
    // list (an inherited tier with the callee's names shadowed out, a host-built one) is scanned as before.
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static NeedCell? LookupWideNeed(NeedEnv env, string name)
    {
        switch (env)
        {
            case WideBoundNeedEnv minted:
                return minted.Find(name);
            case OwnedNeedBindings owned:
                return owned.Find(name);
        }
        for (var i = 0; i < env.Count; i++)
        {
            var binding = env[i];
            if (binding.Name == name) return binding.Cell;
        }
        return null;
    }

    internal static NeedCell? ParameterNeedCell(string name, EvalCtx ctx)
        => LookupNeed(CapturedParameterActivation(name, ctx)?.Needs ?? ctx.NeedEnv, name);

    internal static EvalResult<CountedResult> DemandPlannedParameter(NeedCell cell, string name, SourceSpan? span)
        => DemandParameter(cell, cell.Demand(), name, span);

    private static EvalResult<Algorithm> ResolveNeedParameterAlgorithm(string name, SourceSpan? span, EvalCtx ctx)
    {
        var activation = CapturedParameterActivation(name, ctx);
        // An UNAVAILABLE parameter has no callable to project: the refusal names the parameter, never
        // a missing callable capability (EXPORTED-DETACHED; Lean `projectParameterWith`).
        if (activation is { IsUnavailable: true })
            return UnboundParameter(name, span, ctx);
        if (LookupNeed(activation?.Needs ?? ctx.NeedEnv, name) is { } cell)
        {
            var projected = cell.ProjectCallable();
            if (projected.IsError) return projected.Error;
            return projected.Value is { } callable
                ? EvalResult<Algorithm>.Ok(callable)
                : new EvalError.NotAnAlgorithm($"param({name})") { Span = span };
        }
        // No supplied cell: nothing binds the name on any channel. Lean: `resolveAlg (.param x)`.
        return new EvalError.NotAnAlgorithm($"param({name})") { Span = span };
    }

    private static EvalResult<CountedResult> DemandParameter(NeedCell cell, EvalResult<CountedResult> result, string name, SourceSpan? span)
        => result.IsError && cell.Slice is null && cell.Source is Expr.AlgorithmExpr
            ? ParameterSlotFailure(name, span, result.Error) : result;

    /// <summary>
    /// The supplied cell of one written argument slot (Lean <c>supplyNeed</c>): a bound parameter
    /// transports its existing cell; every other expression becomes a suspended cell whose
    /// suspension (<see cref="ExpressionSuspension"/>: the caller context and value environment)
    /// is kept as data. In a fully retaining run (J7, <see cref="EvaluationBudget.RetainsInvocationPlans"/>),
    /// a WRITTEN INVOCATION (<see cref="IsPlannableCall"/>, META-S3-4: a call through a name, parameter or
    /// argumentless path, or an argument-bearing dot edge) IS an invocation plan
    /// (<see cref="InvocationPlan"/>): its VALUE executes through the plan's route and one supply
    /// (<see cref="EvalPlannedCallCounted"/>). An argumentless dot edge whose CALLABLE may be a
    /// RUNTIME projection (<see cref="IsRuntimeProjectionSource"/>, META-S3-1) gets its projection
    /// node — an edge spelled <c>Algorithm</c> whose intrinsic route is not statically excluded as a
    /// link (<see cref="LinkSuspension"/>, CR-15); a statically selected member stays identity-only.
    /// <paramref name="retained"/> marks a cell an owner establishes once and retains (a link's
    /// receiver, a plan's callee cell), which is retry-stable and therefore exempt from Guard B.
    /// <paramref name="unobserved"/> (per-site retention, <see cref="EvaluationBudget.UsesPerSiteInvocationPlans"/>)
    /// marks a slot whose resolved callee cannot pass the cell on (<see cref="IsUnobservedSupplySlot"/>): a
    /// written invocation there keeps the ordinary suspension, exactly as in a run without plans.
    /// A <paramref name="literalElement"/> transports a parameter by the same rule. A fresh cell at
    /// that site belongs to the literal and has only a VALUE channel.
    /// <para>THE TRANSPORT OF AN UNAVAILABLE PARAMETER IS REFUSED (EXPORTED-DETACHED, November 2026):
    /// a parameter whose lexical owner has no usable activation
    /// (<see cref="ParameterActivation.IsUnavailable"/>) has no cell to transport, and none is
    /// allocated for it. The supplier answers with a REFUSED cell (<see cref="NeedCell.Refusal"/>:
    /// both channels completed with <see cref="EvalError.UnknownName"/> at the written occurrence).
    /// A written argument supply fails with that refusal while it is formed
    /// (<c>FormNeedSupply</c>), whether or not the receiver would ever demand the argument; a
    /// plan's callee cell, a link's receiver cell and a parameter-row alias's binding cell are
    /// demanded or projected by the operation that establishes them, which reports the same
    /// refusal, and no owner retains it: the callee and receiver slots publish only a successful
    /// transport (<see cref="InvocationPlan.CalleeCell"/>, <see cref="LinkSuspension.Receiver"/>), and a
    /// parameter row's cell is supplied again at each use. Lean: <c>supplyNeed</c> over
    /// <c>capturedParameterActivation?</c>.</para>
    /// </summary>
    internal static NeedCell SupplyCell(Expr expression, EvalCtx caller, ValEnv values, bool retained = false,
        bool unobserved = false, bool literalElement = false)
    {
        if (expression is Expr.Param(var name))
        {
            var parameterValues = values;
            var parameterCtx = ParameterContext(name, caller, ref parameterValues);
            if (LookupNeed(parameterCtx.NeedEnv, name) is { } existing) return existing;
            if (UnavailableParameterRefusal(name, expression.Span, caller) is { } refusal)
                return NeedCell.Refused(refusal, expression);
            if (!literalElement) values = parameterValues;
        }
        ExpressionSuspension suspension;
        var runtimeProjection = false;
        if (caller.Budget.RetainsInvocationPlans && !unobserved && !literalElement && IsPlannableCall(expression))
        {
            caller.Observations?.RecordInvocationPlan();
            suspension = new InvocationPlan(caller, values);
        }
        else if (expression is Expr.DotCall { Args: null } edge && IsRuntimeProjectionSource(edge, caller.Budget))
        {
            if (!retained && !literalElement) NeedCell.ThrowIfAllocatingRuntimeProjectionWhileObserving();
            runtimeProjection = true;
            suspension = edge.UsesDotAlgorithmIntrinsic() ? new LinkSuspension(caller, values) : new ExpressionSuspension(caller, values);
        }
        else if (caller.Budget.MayReachRuntimeAliases && MayResolveThroughAlias(expression)
            && (caller.Budget.HasDeferredModuleRegions || ReferenceReachesRuntimeAlias(expression, caller)))
        {
            // META-S3-2: resolving this reference's identity may reach a runtime-target alias's runtime
            // projection, so the reference cell is a runtime projection from its formation — never
            // runtime work under an identity-only cell lock, and never a second wrapper cell. The
            // classification projects nothing (Option S): a route decision it cannot make without
            // projecting a runtime receiver makes the cell a runtime projection.
            if (!retained && !literalElement) NeedCell.ThrowIfAllocatingRuntimeProjectionWhileObserving();
            runtimeProjection = true;
            suspension = new ExpressionSuspension(caller, values);
        }
        else suspension = literalElement ? new ElementSuspension(caller, values) : new ExpressionSuspension(caller, values);

        if (literalElement)
        {
            // Keep the same run-wide classification for later paths and the same VALUE route
            // and blame for this expression. Only the literal owns the cell we allocate here.
            if (runtimeProjection) caller.Budget.NoteRuntimeProjection();
            LazyStageTestSeam.NoteElementSuspension(suspension);
            return new NeedCell(expression, suspension, caller.Budget, caller.Budget.CancellationToken);
        }
        return new NeedCell(expression, suspension, caller.Budget, runtimeProjection, caller.Budget.CancellationToken);
    }

    /// <summary>
    /// The cell of one DEFERRED LIST ELEMENT (lazy collections, issue #204): the supplied cell of
    /// the written element (<see cref="SupplyCell"/> — a parameter element is the parameter's own
    /// cell), except that a plainly suspended expression is an <see cref="ElementSuspension"/>: an
    /// element is no argument, so its failure is reported as the element's own, exactly as the
    /// literal reported it when it evaluated its elements itself.
    /// </summary>
    internal static NeedCell SupplyElementCell(Expr element, EvalCtx caller, ValEnv values)
        => SupplyCell(element, caller, values, literalElement: true);

    /// <summary>
    /// The suspension of a deferred LIST ELEMENT: an ordinary suspended expression whose value
    /// boundary blames no argument slot (<see cref="FinishSuppliedValue"/>). Its cell is a list
    /// position's VALUE alone — no CALLABLE projection or META reads it and no plan executes it —
    /// so the cell lets go of it once its VALUE computation has ended
    /// (<see cref="NeedCell.ReleaseElementSuspension"/>, C# implementation only): a completed
    /// element's outcome never needs the literal's environment, which can hold an earlier list.
    /// </summary>
    internal sealed class ElementSuspension(EvalCtx caller, ValEnv values) : ExpressionSuspension(caller, values);

    /// <summary>
    /// The written REFERENCE shapes whose identity resolution normalizes a callable alias (FWD-02): a
    /// name, an argumentless dot path, and an inline alias block. Every other written expression is a
    /// value with no identity, or a parameter, whose own cell is transported.
    /// </summary>
    private static bool MayResolveThroughAlias(Expr expression)
        => expression is Expr.Resolve or Expr.DotCall { Args: null } or Expr.AlgorithmExpr { Algorithm: Algorithm.Alias };

    /// <summary>
    /// THE SUPPLY-TIME CLASSIFICATION (C# implementation only; Lean <c>supplyNeed</c> classifies nothing):
    /// whether the identity resolution of a written REFERENCE may reach a runtime-target alias (META-S3-2;
    /// M4★): its binding — a name by the ownership-first lookup, an inline alias block itself — is an
    /// alias whose STATIC structure chase (references followed statically, a carrier the end:
    /// <see cref="StructureMayReachRuntimeAlias"/>) ends at a runtime-target alias, or a dot path some
    /// receiver or member of which does (<see cref="DotPathReachesRuntimeAlias"/>). Static identity work
    /// only, exactly the steps the reference's own projection takes first, so it never resolves a
    /// carrier's target. NOTHING IS PROJECTED, an <c>.Algorithm</c> route decision included (Option S,
    /// owner decision 2026-12-07): a decision is read from what is settled or decidable statically, and an
    /// unsettled decision that would have to project a runtime receiver counts as reaching one. The cell
    /// is then a runtime projection, resolved through the proper synchronous or asynchronous path when its
    /// CALLABLE is demanded; a route that turns out static there gives the outcome an identity-only
    /// cell's projection would give. A static resolution failure is no reach: the reference keeps the static
    /// rule (absence lifted, any other failure propagated), as Lean's <c>projectNeedWritten</c>. A
    /// parameter-rooted path and an <c>.Algorithm</c> link are classified by
    /// <see cref="IsRuntimeProjectionSource"/> before this.
    /// </summary>
    private static bool ReferenceReachesRuntimeAlias(Expr expression, EvalCtx caller)
    {
        // Lean supplyNeed suspends a written reference. A static chase here classifies the cell
        // before either channel is used. Keep the access watermark, but record inputs only when
        // that channel actually runs in the suspension's original context.
        if (caller.InputRecord is not null)
            caller = caller.MarkInputRecord(null);
        switch (expression)
        {
            case Expr.Resolve(var name):
            {
                if (caller.CallStack.Count == 0)
                    return false;
                var binding = LookupLexicalRaw(caller.CallStack[0], name, caller);
                return binding.IsOk
                    && binding.Value.ResolvedAlgorithm is Algorithm.Alias alias
                    && StructureMayReachRuntimeAlias(alias, caller, binding.Value.Binding);
            }

            case Expr.DotCall edge:
                return DotPathReachesRuntimeAlias(edge, caller);

            case Expr.AlgorithmExpr { Algorithm: Algorithm.Alias inline }:
                return StructureMayReachRuntimeAlias((Algorithm.Alias)WireToCaller(caller, inline), caller, null);

            default:
                return false;
        }
    }

    /// <summary>
    /// Whether the static navigation of the argumentless dot path <paramref name="edge"/> — its head by the
    /// ownership-first lookup, each receiver read through its STATIC structure, each DECLARED member wired
    /// to it — may meet a runtime-target alias: a receiver whose static structure ends at one, or a final
    /// member whose static structure chase reaches one, each read by the supply-time classification
    /// (<see cref="AliasChase.SupplyClassification"/>: nothing projected, an unsettled <c>.Algorithm</c>
    /// route decision that would have to project counts as reaching one). The projection of such a path
    /// performs runtime work, so its cell is a runtime projection from formation. Static work only; a
    /// failure is no reach, a member the receiver declares more than once included (the projection refuses it,
    /// <see cref="LookupMemberNotingRepeat"/>).
    /// </summary>
    private static bool DotPathReachesRuntimeAlias(Expr.DotCall edge, EvalCtx caller)
    {
        if (edge.Args is not null)
            return false;
        var edges = new List<Expr.DotCall>();
        Expr head = edge;
        while (head is Expr.DotCall { Args: null } step)
        {
            edges.Add(step);
            head = step.Target;
        }
        edges.Reverse();

        Algorithm value;
        switch (head)
        {
            case Expr.Resolve(var name):
            {
                if (caller.CallStack.Count == 0)
                    return false;
                var binding = LookupLexicalRaw(caller.CallStack[0], name, caller);
                if (binding.IsError)
                    return false;
                value = binding.Value.ResolvedAlgorithm;
                break;
            }

            case Expr.AlgorithmExpr(var block):
                value = WireToCaller(caller, block);
                break;

            default:
                return false;
        }

        foreach (var step in edges)
        {
            if (value is Algorithm.Alias receiver)
            {
                var end = ChaseAlias(receiver, caller, AliasChase.SupplyClassification);
                if (end.IsError)
                    return false;
                if (end.Value.Kind == AliasChaseEndKind.Runtime)
                    return true;
                value = end.Value.Algorithm;
            }

            // A missing member, or one the receiver declares twice (which the projection refuses), is a static
            // failure: no reach.
            if (LookupMemberNotingRepeat(value, step.Name, caller.Budget, out var duplicated) is not { } member || duplicated)
                return false;
            value = ChildOfInContext(value, member.Value, caller);
        }

        return value is Algorithm.Alias final && StructureMayReachRuntimeAlias(final, caller, null);
    }

    /// <summary>
    /// The VALUE of a written argument's cell, run inside the cell's single flight: the expression
    /// in its caller context — or, for an invocation plan, the plan's execution — finished at the
    /// argument's value boundary with any failure blamed on its written slot.
    /// </summary>
    internal static EvalResult<CountedResult> EvalSuspendedValue(NeedCell cell, ExpressionSuspension suspension)
    {
        var source = cell.Source!;
        // META-S3-4 (D-3): a planned `.Algorithm` invocation's retained receiver is read by the ordinary
        // invocation receiver evaluator.
        if (suspension is InvocationReceiverSuspension receiver)
            return EvalInvocationReceiver(receiver);
        if (suspension is LinkSuspension link && TryEvalLinkValue((Expr.DotCall)source, link) is { } linked)
            return FinishSuppliedLinkValue(source, suspension, linked);
        return FinishSuppliedValue(source, suspension, suspension is InvocationPlan plan
            ? EvalPlannedCallCounted(plan, byInvocation: false)
            : EvalCounted(source, suspension.Caller, suspension.Values));
    }

    /// <summary>MIRROR OF <see cref="EvalSuspendedValue"/> — keep in lock-step.</summary>
    internal static async ValueTask<EvalResult<CountedResult>> EvalSuspendedValueAsync(NeedCell cell, ExpressionSuspension suspension)
    {
        var source = cell.Source!;
        if (suspension is InvocationReceiverSuspension receiver)
            return await EvalInvocationReceiverAsync(receiver).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (suspension is LinkSuspension link
            && await TryEvalLinkValueAsync((Expr.DotCall)source, link).ConfigureAwait(FoldTrampoline.CaptureFoldContext) is { } linked)
            return FinishSuppliedLinkValue(source, suspension, linked);
        return FinishSuppliedValue(source, suspension, suspension is InvocationPlan plan
            ? await EvalPlannedCallCountedAsync(plan, byInvocation: false).ConfigureAwait(FoldTrampoline.CaptureFoldContext)
            : await EvalCountedAsync(source, suspension.Caller, suspension.Values).ConfigureAwait(FoldTrampoline.CaptureFoldContext));
    }

    /// <summary>
    /// The value boundary of a supplied cell: a written argument's failure is blamed on its slot and
    /// its value re-counted at the argument boundary. A cell supplied under an ALIAS head — a
    /// runtime-target alias's binding cell and the cells it establishes (FWD-02, META-S3-2) — is that
    /// alias's PROPERTY BODY: its outcome is the body's own, with property-style provenance and no
    /// argument slot; the binding cell of an EXPORTED alias, whose row is a detached evaluation, names the
    /// alias on a refusal of an input of its own enclosing calls (<see cref="FrameExportedAliasRowRefusal"/>).
    /// </summary>
    // Keep finishing out of the recursive VALUE frame. Passing EvalCtx by value here made
    // Debug reserve its copies while the child was still evaluating (+704 B per level).
    // The suspension already owns that context; read it only after the child returns.
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static EvalResult<CountedResult> FinishSuppliedValue(Expr source, ExpressionSuspension suspension, EvalResult<CountedResult> result)
        => suspension.Caller.Head is Algorithm.Alias ? (result.IsError ? FrameExportedAliasRowRefusal(suspension, result.Error) : result)
            // A deferred list element is no argument (issue #204): its failure is its own.
            : result.IsError ? (suspension is ElementSuspension ? result : BlameWrittenArgumentSlot(source, result.Error))
            : ReCountValueBoundary(result);

    // A link's VALUE under an alias head is the property body's row `X.Algorithm`: its failure carries
    // the row's dot-call context and position, exactly as evaluating the row reports it.
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static EvalResult<CountedResult> FinishSuppliedLinkValue(Expr source, ExpressionSuspension suspension, EvalResult<CountedResult> linked)
        => FinishSuppliedValue(source, suspension, suspension.Caller.Head is Algorithm.Alias
            ? WithSpanOf(source, WithDotCallCtx((Expr.DotCall)source, suspension.Caller, linked)) : linked);

    // The CALLABLE half of FinishSuppliedValue's alias arm: a failed projection of an exported alias's binding
    // cell names the alias (FrameExportedAliasRowRefusal); every other outcome is unchanged. Only the failure
    // leaves the projection's frame, which keeps its shape.
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.AggressiveInlining)]
    private static EvalResult<Algorithm?> FinishSuppliedCallable(ExpressionSuspension suspension, EvalResult<Algorithm?> projected)
        => projected.IsError ? FrameExportedAliasRowRefusal(suspension, projected.Error) : projected;

    /// <summary>
    /// The CALLABLE projection of a written argument's cell: identity-only resolution in the
    /// caller context, which evaluates nothing and demands no VALUE — except a supplied
    /// <c>X.Algorithm</c> link, whose projection demands its receiver cell's VALUE and projects
    /// the decoded callee cell (<see cref="ProjectLinkCallable"/>, CR-15), and a parameter-rooted
    /// path, which projects its head parameter's cell; both run as the cell's runtime projection.
    /// An exported alias's own suspended row is a dot path (<see cref="AliasTargetRows.IsRuntimeRow"/>).
    /// Its projection names the alias on a refusal of an input of its own enclosing calls
    /// (<see cref="FinishSuppliedCallable"/>). The asynchronous projection replays this one.
    /// </summary>
    internal static EvalResult<Algorithm?> ProjectSuspendedCallable(NeedCell cell, Expr expression, ExpressionSuspension suspension)
    {
        var caller = suspension.Caller;
        // A dot expression carries the ONE identity its projection gives it in every
        // algorithm-capable position, the callee included (DOT-09).
        if (expression is Expr.DotCall edge)
        {
            if (suspension is LinkSuspension link) return FinishSuppliedCallable(suspension, ProjectLinkCallable(edge, link));
            if (caller.Observations?.SuppliedPathProjected is not null && edge.Args is null)
                return FinishSuppliedCallable(suspension, ProjectDotPathCallableObserved(cell, edge, suspension));
            return FinishSuppliedCallable(suspension, ProjectDotPathCallable(edge, caller));
        }
        if (ShouldWrapArgExprAsValue(expression)) return EvalResult<Algorithm?>.Ok(null);
        // M4★ whole-algorithm transport (Lean `projectNeedWritten`): a name's or an inline block's
        // algorithm is read through its STRUCTURE — a transparent reference is its target, a structural
        // carrier itself, never its forwarding target.
        switch (expression)
        {
            case Expr.Resolve(var name):
            {
                if (caller.CallStack.Count == 0)
                    return new EvalError.UnknownName(name) { Span = expression.Span };
                var raw = caller.Observations?.OpenSelections is null
                    ? LookupLexicalNoted(caller.CallStack[0], name, caller)
                    : LookupSuppliedNameObserved(name, caller);
                if (raw.IsError)
                    return IsLiftableError(raw.Error) ? EvalResult<Algorithm?>.Ok(null) : AtSpanIfMissing(raw.Error, expression.Span);
                return raw.Value.ResolvedAlgorithm is Algorithm.Alias alias
                    ? ProjectThroughAlias(alias, caller, raw.Value.Binding)
                    : EvalResult<Algorithm?>.Ok(raw.Value.ResolvedAlgorithm);
            }

            case Expr.AlgorithmExpr(var block):
            {
                var wired = WireToCaller(caller, block);
                return wired is Algorithm.Alias inline
                    ? ProjectThroughAlias(inline, caller, null)
                    : EvalResult<Algorithm?>.Ok(wired);
            }
        }

        var resolved = ResolveAlg(expression, caller);
        return resolved.IsOk ? EvalResult<Algorithm?>.Ok(resolved.Value)
            : IsLiftableError(resolved.Error) ? EvalResult<Algorithm?>.Ok(null) : resolved.Error;
    }

    /// <summary>
    /// The projection of a supplied dot path (<see cref="ProjectSuspendedCallable"/>) in a run that observes those projections
    /// (<see cref="EvaluationObservations.SuppliedPathProjected"/>): the same identity-only projection
    /// (<see cref="ProjectDotPathCallable"/>), reported once computed with its failure. Observation only, and never inlined,
    /// so the projection's own frame gains nothing.
    /// </summary>
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static EvalResult<Algorithm?> ProjectDotPathCallableObserved(NeedCell cell, Expr.DotCall edge, ExpressionSuspension suspension)
    {
        // References only: the projection frame passes no further context copy.
        var caller = suspension.Caller;
        var projected = ProjectDotPathCallable(edge, caller);
        caller.Observations!.SuppliedPathProjected!.Invoke(cell, caller, projected.IsError ? projected.Error : null);
        return projected;
    }

    /// <summary>
    /// The lookup of a supplied name's projection (<see cref="ProjectSuspendedCallable"/>) in a run that observes its
    /// consumed <c>open</c> selections (<see cref="OpenSelectionObservations"/>): the same consuming lookup, with the
    /// selection it consumes attributed to this projection (ledger R-1; the site the host-parent differential
    /// compares with Lean's <c>projectNeedWritten</c>). Observation only, and never inlined, so the projection's own frame
    /// gains nothing.
    /// </summary>
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static EvalResult<ResolvedLexicalProperty> LookupSuppliedNameObserved(string name, EvalCtx caller)
    {
        var observations = caller.Observations!;
        return LookupLexicalNoted(caller.CallStack[0], name, caller, new OpenSelectionObservations.AttributedLookup(
            OpenSelectionSite.SuppliedName, observations.OpenProviderLevelCount, observations.OpenLevelReuseCount));
    }

    /// <summary>
    /// The CALLABLE of a written reference that selected an alias (Lean: <c>throughAlias</c> in
    /// <c>projectNeedWritten</c>): its STRUCTURE. A reference whose static structure chase reaches a
    /// runtime-target alias is a RUNTIME projection — every failure of its structure propagates
    /// (NEED-06); any other keeps the static rule that a resolution reporting only absence is "no
    /// identity". This runs when the CALLABLE is demanded, so its route decisions read their receivers
    /// through the projecting structure chase, as Lean's do (<see cref="StructureReachesRuntimeAlias"/>),
    /// unlike the supply-time classification (<see cref="ReferenceReachesRuntimeAlias"/>).
    /// </summary>
    private static EvalResult<Algorithm?> ProjectThroughAlias(Algorithm.Alias alias, EvalCtx caller, Property? binding)
    {
        if (StructureReachesRuntimeAlias(alias, caller, binding))
            return ResolveAliasStructure(alias, caller, binding);
        var structure = ResolveAliasStructure(alias, caller, binding);
        return structure.IsOk || !IsLiftableError(structure.Error) ? structure : EvalResult<Algorithm?>.Ok(null);
    }

    /// <summary>
    /// Supplies ONE written argument slot into <paramref name="supply"/> (<see cref="SupplyCell"/>),
    /// or reports that its transport is refused: the argument is a parameter that is UNAVAILABLE at
    /// the supplying site (<see cref="NeedCell.Refusal"/>), which no supply may hold. Kept out of
    /// <see cref="FormNeedSupply"/> so that the formation's state machine gains no local: a Debug
    /// build hoists every local of an async method into its heap-allocated state machine, and the
    /// formation runs once per call of every kind.
    /// </summary>
    private static bool TrySupplyArgument(List<NeedCell> supply, Expr argument, EvalCtx caller, ValEnv values, bool unobserved)
    {
        var cell = SupplyCell(argument, caller, values, unobserved: unobserved);
        if (cell.Refusal is not null)
            return false;
        supply.Add(cell);
        return true;
    }

    /// <summary>
    /// The refusal <see cref="TrySupplyArgument"/> reported, rebuilt on the failure path only: the
    /// structured <see cref="EvalError.UnknownName"/> of the unavailable parameter, at its written
    /// occurrence (<see cref="UnavailableParameterRefusal"/>).
    /// </summary>
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static EvalError TransportRefusal(Expr argument, EvalCtx caller)
        => argument is Expr.Param(var name) && UnavailableParameterRefusal(name, argument.Span, caller) is { } refusal
            ? refusal
            : throw new InvalidOperationException("A refused transport is the transport of an unavailable parameter.");

    // Sync formation has no suspending operation. Both engines execute this one ordered
    // supply algorithm; only the evaluation of an arbitrary spread has an async twin.
    // `boundCallee` is the RESOLVED, alias-normalized callee whose patterns bind this supply, when the
    // caller knows it: in a per-site run (EvaluationBudget.UsesPerSiteInvocationPlans) a written
    // invocation at an effective slot that callee cannot pass on gets an ordinary cell
    // (IsUnobservedSupplySlot). After an explicit spread the effective slots are unknown, so every later
    // slot stays conservative. Null (every other caller) keeps full retention.
    private static async ValueTask<EvalResult<IReadOnlyList<NeedCell>>> FormNeedSupply(
        OutputBundle arguments, EvalCtx caller, ValEnv values, bool asynchronous, List<Expr?>? sources = null,
        Algorithm? boundCallee = null)
    {
        FoldTrampoline.ForkHostScope();
        if (!caller.Budget.UsesPerSiteInvocationPlans)
            boundCallee = null;
        var supply = new List<NeedCell>(arguments.Count);
        // SEC-01: the supply is transient-bounded (TransientSupply); an overflowed supply forms
        // count-only to its end, then is refused at the slot that overflowed it.
        TransientSupply bound = default;
        SourceSpan? overflowAt = null;
        // Indexed, in written order: the bundle's iterator-method enumerator would cost one heap
        // object per call of every kind (PERF-ORD-1 F0360).
        for (var index = 0; index < arguments.Count; index++)
        {
            var argument = arguments[index];
            if (argument is not Expr.SequenceSpread spread)
            {
                var overflowed = bound.Overflowed;
                if (AdmitTransient(caller.Budget, ref bound, 1, expansion: false))
                {
                    var unobserved = boundCallee is not null && IsPlannableCall(argument)
                        ? IsUnobservedSupplySlot(boundCallee, index, caller.Budget) : false;
                    if (!unobserved.HasValue)
                        return EvalError.HostTermination.Marker;
                    // The transport of an unavailable parameter fails the formation itself, before
                    // any later slot is formed and whether or not the receiver demands this one.
                    if (!TrySupplyArgument(supply, argument, caller, values, unobserved.Value))
                        return TransportRefusal(argument, caller);
                    sources?.Add(argument);
                }
                if (bound.Overflowed && !overflowed)
                    overflowAt = argument.Span;
                continue;
            }
            // A spread's cardinality is known only after formation: later slots are not effective slots.
            boundCallee = null;
            var formed = await FormSpreadSupplySlot(spread, caller, values, asynchronous, supply, sources, bound).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
            if (formed.Failure is { } failure)
                return failure;
            if (formed.Supply.Overflowed && !bound.Overflowed)
                overflowAt = spread.Span;
            bound = formed.Supply;
        }
        return bound.Overflowed
            ? RefuseTransientSupply(caller.Budget, bound, overflowAt)
            : EvalResult<IReadOnlyList<NeedCell>>.Ok(supply);
    }

    /// <summary>
    /// The ONE formation of an explicit spread slot, shared by every supply a written expression
    /// list forms — a call's arguments (<see cref="FormNeedSupply"/>) and a postfix selection's
    /// selectors (<see cref="FormSelectionSupply"/>): the known slice of a collector, reached by a
    /// parameter, a name or a member path, directly, through transparent references, or through a
    /// parameter that received such a reference as one ordinary argument
    /// (<see cref="WrittenCollectorSlice"/>, THE ONE retained-slice rule), is
    /// transported unforced; any other spread operand is evaluated NOW, during formation, and
    /// opened one boundary into Ready items — except that when the value its LAST star opens is an
    /// ARGUMENT VIEW (CallReference S2), the slot transports that view's ORIGINAL cells (the plan's
    /// one sticky supply, <see cref="PrepareArgumentView"/>), each with its own written source, and
    /// demands none of them: no copy, no Ready wrapper, no second preparation. Appends the slot's cells
    /// to <paramref name="supply"/> (and their written sources to <paramref name="sources"/>) and
    /// returns the formation failure, if any. Lean: <c>NeedSupply.slot</c>, whose known-slice test is
    /// <c>spreadCollectorSlice?</c> and whose computed spread is <c>evalSupplySpread</c>.
    /// <para>The supply is TRANSIENT-BOUNDED (SEC-01, <see cref="AdmitTransient"/>): the slot's
    /// cardinality — a known slice's or view's cell count, a computed spread's opened item count — is
    /// admitted into <paramref name="bound"/> BEFORE any cell is appended or created; an overflowed
    /// supply only counts the slot (the computed spread is still evaluated, exactly as without the
    /// bound). Returns the updated bound with the formation failure.</para>
    /// </summary>
    private static async ValueTask<SpreadSlotFormation> FormSpreadSupplySlot(
        Expr.SequenceSpread argument, EvalCtx caller, ValEnv values, bool asynchronous,
        List<NeedCell> supply, List<Expr?>? sources, TransientSupply bound)
    {
        FoldTrampoline.ForkHostScope();
        // The operand's retained slice, found without allocating a cell for any other operand: a
        // parameter reads the cell SupplyCell would transport, and a written name or member path
        // the cell its transparent chain ends at (A-2). A reference that crossed an ordinary
        // argument boundary is OBSERVED here, only because this star executes: the argument stays
        // its own one cell, with its own VALUE and CALLABLE, and only its slice is opened.
        var slice = asynchronous
            ? await WrittenCollectorSliceAsync(argument.Operand, caller).ConfigureAwait(FoldTrampoline.CaptureFoldContext)
            : WrittenCollectorSlice(argument.Operand, caller);
        if (slice is { } known)
        {
            if (AdmitTransient(caller.Budget, ref bound, known.Count, expansion: true))
            {
                supply.AddRange(known);
                if (sources is not null) sources.AddRange(known.Select(static cell => cell.Source));
            }
            return new(null, bound);
        }
        // The spread node's dispatch checkpoint, which EvalCounted charges before its spread arm; the
        // operand is then evaluated ONCE and opened exactly as EvalSequenceSpreadCounted opens it
        // (it owns output-less spread diagnostics), with the last star's view left to transport.
        if (caller.Budget.TryChargeExpressionNodeWork() is { } nodeWorkError)
            return new(nodeWorkError, bound);
        var operand = PeelSpreadLayers(argument, out var layers);
        var operandR = asynchronous
            ? await EvalSequenceSpreadOperandValueAsync(operand, caller, values).ConfigureAwait(FoldTrampoline.CaptureFoldContext)
            : EvalSequenceSpreadOperandValue(operand, caller, values);
        if (operandR.IsError) return new(operandR.Error, bound);
        var openedSpread = await OpenSpreadLayers(operandR.Value, layers, argument, caller, transportView: true, asynchronous).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        var opened = openedSpread.Items;
        if (openedSpread.View is { } view)
        {
            var cells = asynchronous
                ? await PrepareArgumentViewAsync(view, caller).ConfigureAwait(FoldTrampoline.CaptureFoldContext)
                : PrepareArgumentView(view, caller);
            if (cells.IsError) return new(AtSpanIfMissing(cells.Error, argument.Span), bound);
            if (AdmitTransient(caller.Budget, ref bound, cells.Value.Count, expansion: true))
            {
                supply.AddRange(cells.Value);
                if (sources is not null)
                    foreach (var cell in cells.Value)
                        sources.Add(cell.Source);
            }
            return new(null, bound);
        }
        if (opened.IsError) return new(opened.Error, bound);
        if (AdmitTransient(caller.Budget, ref bound, CountedTopLevelValueCount(opened.Value), expansion: true))
        {
            foreach (var item in CountedTopLevelValues(opened.Value))
            {
                supply.Add(NeedCell.Ready(new(item, item.ValueCount())));
                sources?.Add(null);
            }
        }
        return new(null, bound);
    }

    /// <summary>
    /// Whether <paramref name="reference"/> can be a written static reference a transparent chain reads
    /// through at all: the run's admitted program holds a runtime-row alias, the site has an owner, and
    /// the expression is a name or a member path. Everything else skips classification outright.
    /// </summary>
    private static bool MayBeTransparentReference(Expr reference, EvalCtx ctx)
        => ctx.Budget.MayReachRuntimeAliases && ctx.CallStack.Count > 0 && StaticAliasTargets.IsStaticPath(reference);

    /// <summary>
    /// THE CELL A TRANSPARENT REFERENCE READS (VAR-03 / FWD-03, audit finding A-2): the parameter row a
    /// written static reference, a name or a member path (<see cref="StaticAliasTargets.IsStaticPath"/>),
    /// reads through transparent references only (<see cref="StaticReferenceTerminal"/>: selection,
    /// accessibility and the one alias chase), found in the alias's own context, exactly as
    /// <see cref="AliasBindingCell"/> finds it: the retained cell a bare read would demand, which a
    /// shadowing parameter of the reading site cannot capture. <c>null</c> when the read ends anywhere
    /// else: a structural carrier, a static terminal binding or any other runtime row. Reads only: it
    /// demands and allocates no cell and adds no semantic charge. Lookup may allocate transient state. Lean:
    /// <c>EvalBody.transparentRetainedCell?</c>.
    /// </summary>
    private static EvalResult<NeedCell?> TransparentReferenceCell(Expr reference, EvalCtx ctx)
    {
        var terminal = StaticReferenceTerminal(reference, ctx);
        if (terminal.IsError)
            return terminal.Error;
        return EvalResult<NeedCell?>.Ok(
            terminal.Value is { Algorithm: Algorithm.Alias { IsReference: true, Target: Expr.Param(var row) } alias, CrossesCarrier: false }
                ? ParameterNeedCell(row, ctx.Push(alias))
                : null);
    }

    /// <summary>
    /// THE ONE RETAINED-SLICE RULE of selective collector observation and spread transport (November
    /// 2026; NEED-07): the exact slice <paramref name="cell"/> retains. A collector cell retains its own slice; a suspended
    /// written reference retains what its transparent target's cell retains
    /// (<see cref="TransparentReferenceCell"/>, in the reference's captured caller context); nothing else
    /// retains one, however equal its eventual value. A long forwarding chain is this ONE loop, never a
    /// recursion, and it ends because each hop reaches a cell its predecessor's caller already held.
    /// Classification neither demands nor projects a cell and allocates no cell. Lookup may allocate
    /// transient state. Any failure is "no retained slice": the
    /// consumer's ordinary path then evaluates the reference and reports that failure itself, so an
    /// inaccessible member or a failed projection is never turned into a success. Lean:
    /// <c>EvalBody.retainedCellSlice?</c>.
    /// </summary>
    private static EvalResult<IReadOnlyList<NeedCell>?> RetainedCellSliceOutcome(NeedCell cell)
    {
        while (true)
        {
            if (cell.Slice is { } slice)
                return EvalResult<IReadOnlyList<NeedCell>?>.Ok(slice);
            if (cell.Suspension is not { } suspension || !MayBeTransparentReference(cell.Source!, suspension.Caller))
                return EvalResult<IReadOnlyList<NeedCell>?>.Ok(null);
            var next = TransparentReferenceCell(cell.Source!, suspension.Caller);
            if (next.IsError)
                return next.Error;
            if (next.Value is not { } target)
                return EvalResult<IReadOnlyList<NeedCell>?>.Ok(null);
            cell = target;
        }
    }

    /// <summary>The synchronous engine's read of <see cref="RetainedCellSliceOutcome"/>.</summary>
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static IReadOnlyList<NeedCell>? RetainedCellSlice(NeedCell cell)
        => cell.Slice ?? (RetainedCellSliceOutcome(cell) is { IsOk: true } outcome ? outcome.Value : null);

    /// <summary>The async twin of <see cref="RetainedCellSlice"/>: the ONE resolver through <see cref="ResolveAsync{TState,T}"/>.</summary>
    private static async ValueTask<IReadOnlyList<NeedCell>?> RetainedCellSliceAsync(NeedCell cell, EvalCtx ctx)
    {
        if (cell.Slice is { } slice)
            return slice;
        if (cell.Suspension is not { } suspension || !MayBeTransparentReference(cell.Source!, suspension.Caller))
            return null;
        var outcome = await ResolveAsync(ctx, cell, static start => RetainedCellSliceOutcome(start)).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        return outcome.IsOk ? outcome.Value : null;
    }

    /// <summary>
    /// The cell a WRITTEN RECEIVER starts its retained-slice chain from: a parameter's own cell, or the
    /// cell a name or member path reads through its transparent chain. Lean: the first half of
    /// <c>EvalBody.writtenCollectorSlice?</c>.
    /// </summary>
    private static EvalResult<IReadOnlyList<NeedCell>?> WrittenCollectorSliceOutcome(Expr receiver, EvalCtx ctx)
    {
        var start = TransparentReferenceCell(receiver, ctx);
        if (start.IsError)
            return start.Error;
        return start.Value is { } cell ? RetainedCellSliceOutcome(cell) : EvalResult<IReadOnlyList<NeedCell>?>.Ok(null);
    }

    /// <summary>
    /// The slice a selection's written receiver or a spread's written operand retains, without a VALUE
    /// demand (Lean: <c>EvalBody.writtenCollectorSlice?</c>; a single-star spread reads it through
    /// <c>EvalBody.transparentCollectorSlice?</c>): only a parameter, a name or a member path can retain
    /// one, so every other expression, and an ordinary program's every name, costs one test here.
    /// </summary>
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static IReadOnlyList<NeedCell>? WrittenCollectorSlice(Expr receiver, EvalCtx ctx)
    {
        if (receiver is Expr.Param(var name))
            return ParameterNeedCell(name, ctx) is { } parameter ? RetainedCellSlice(parameter) : null;
        return MayBeTransparentReference(receiver, ctx) && WrittenCollectorSliceOutcome(receiver, ctx) is { IsOk: true } outcome
            ? outcome.Value
            : null;
    }

    /// <summary>The async twin of <see cref="WrittenCollectorSlice"/>.</summary>
    private static async ValueTask<IReadOnlyList<NeedCell>?> WrittenCollectorSliceAsync(Expr receiver, EvalCtx ctx)
    {
        if (receiver is Expr.Param(var name))
            return ParameterNeedCell(name, ctx) is { } parameter ? await RetainedCellSliceAsync(parameter, ctx).ConfigureAwait(FoldTrampoline.CaptureFoldContext) : null;
        if (!MayBeTransparentReference(receiver, ctx))
            return null;
        var outcome = await ResolveAsync(ctx, (receiver, ctx), static state => WrittenCollectorSliceOutcome(state.receiver, state.ctx)).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        return outcome.IsOk ? outcome.Value : null;
    }

    /// <summary>
    /// The entry checks of a retained collector's observation, which no element demand may supply: a
    /// metadata read observes cancellation and run terminality exactly as the collector's whole VALUE
    /// demand did (NEED-09), and a selected cell's demand never absorbs a terminal run.
    /// </summary>
    private static EvalError? RetainedObservationTerminal(EvalCtx ctx)
        // The run's token, then its terminal state. A cancellation throws here, or — inside an
        // asynchronous twin run's host-termination boundary — is retained by the run and returned.
        => ctx.Budget.ObserveToken(ctx.Budget.CancellationToken) ?? ctx.Budget.CheckContinuation();

    /// <summary>
    /// The VALUE TERMINAL of a written STATIC REFERENCE, without evaluating it (A-2): a name's is the VALUE
    /// lookup every read of that name takes (<see cref="LookupLexicalForValue"/>); a member path's is the
    /// VALUE chase of the member <see cref="ResolveStaticPath"/> selects at the site — each receiver read
    /// through its static structure, each member declared and accessible, as an alias over the same path
    /// reads it — so <c>Box.A</c> is the terminal of the selected member <c>A</c>, never of <c>Box</c>'s
    /// output. Lean: <c>EvalBody.staticReferenceTerminal</c>.
    /// </summary>
    private static EvalResult<AliasTerminal> StaticReferenceTerminal(Expr reference, EvalCtx ctx)
    {
        if (reference is Expr.Resolve(var name))
        {
            var resolved = LookupLexicalForValue(ctx.CallStack[0], name, ctx);
            return resolved.IsError
                ? resolved.Error
                : EvalResult<AliasTerminal>.Ok(new AliasTerminal(resolved.Value.ResolvedAlgorithm, null, IsRuntime: false, resolved.Value.CrossesCarrier));
        }

        var selected = ResolveStaticPath(ctx.CallStack[0], (Expr.DotCall)reference, ctx, out var hop);
        if (selected.IsError)
            return selected.Error;
        return selected.Value is Algorithm.Alias alias
            ? ResolveAliasValueTerminal(alias, ctx, hop?.Binding)
            : EvalResult<AliasTerminal>.Ok(new AliasTerminal(selected.Value, null, IsRuntime: false));
    }

    /// <summary>One spread slot's formation (<see cref="FormSpreadSupplySlot"/>): its failure, if any, and the supply's updated SEC-01 bound.</summary>
    private readonly record struct SpreadSlotFormation(EvalError? Failure, TransientSupply Supply);

    /// <summary>
    /// Forms the SELECTOR SUPPLY of a postfix selection <c>R[s1, …, sn]</c> exactly as a call forms
    /// its arguments (Lean: <c>formNeedSupply</c>): every explicit spread slot runs now, in written
    /// order, through the ONE spread formation (<see cref="FormSpreadSupplySlot"/>), and the first
    /// spread failure stops formation; every ORDINARY slot stays an unevaluated written expression,
    /// demanded later — left to right, after formation — as a machine child of the selection frame.
    /// Evaluating that private slot at its turn is observably its suspended cell's first demand:
    /// nothing else can reach the cell, a parameter slot reads its own transported cell through the
    /// ordinary parameter read. An unavailable parameter fails at transport, before selector
    /// demand. Earlier spread failures still take precedence.
    /// </summary>
    private static async ValueTask<EvalResult<List<SuppliedSelector>>> FormSelectionSupply(
        Expr.Index selection, EvalCtx ctx, ValEnv valEnv, bool asynchronous)
    {
        FoldTrampoline.ForkHostScope();
        var supplied = new List<SuppliedSelector>(selection.Selectors.Count);
        List<NeedCell>? cells = null;
        // SEC-01: the selector supply is transient-bounded like a call's (FormNeedSupply).
        TransientSupply bound = default;
        SourceSpan? overflowAt = null;
        foreach (var slot in selection.Selectors)
        {
            if (slot is not Expr.SequenceSpread spread)
            {
                if (slot is Expr.Param(var name) && UnavailableParameterRefusal(name, slot.Span, ctx) is { } refusal)
                    return refusal;
                var overflowed = bound.Overflowed;
                if (AdmitTransient(ctx.Budget, ref bound, 1, expansion: false))
                    supplied.Add(new SuppliedSelector(slot, null));
                if (bound.Overflowed && !overflowed)
                    overflowAt = slot.Span ?? selection.Span;
                continue;
            }
            cells ??= [];
            cells.Clear();
            var formed = await FormSpreadSupplySlot(spread, ctx, valEnv, asynchronous, cells, sources: null, bound).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
            if (formed.Failure is { } failure)
                return AtSpanIfMissing(failure, slot.Span ?? selection.Span);
            if (formed.Supply.Overflowed && !bound.Overflowed)
                overflowAt = slot.Span ?? selection.Span;
            bound = formed.Supply;
            foreach (var cell in cells)
                supplied.Add(new SuppliedSelector(slot, cell));
        }
        return bound.Overflowed
            ? RefuseTransientSupply(ctx.Budget, bound, overflowAt)
            : EvalResult<List<SuppliedSelector>>.Ok(supplied);
    }

    /// <summary>The synchronous engine's call of <see cref="FormSelectionSupply"/>, kept out of the spine machine's frame.</summary>
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static EvalResult<List<SuppliedSelector>> FormSelectionSupplySync(Expr.Index selection, EvalCtx ctx, ValEnv valEnv)
        => FormSelectionSupply(selection, ctx, valEnv, asynchronous: false).GetAwaiter().GetResult();

    private static ValueTask<EvalResult<CountedResult>> DemandCell(NeedCell cell, bool asynchronous)
        => asynchronous ? cell.DemandAsync() : new(cell.Demand());

    private static async ValueTask<EvalResult<IReadOnlyList<ResolvedArgumentAlgorithm>>> ResolveNeedSupply(
        OutputBundle args, EvalCtx ctx, ValEnv values, bool asynchronous, Algorithm? boundCallee = null)
    {
        FoldTrampoline.ForkHostScope();
        var sources = new List<Expr?>(args.Count);
        var formed = await FormNeedSupply(args, ctx, values, asynchronous, sources, boundCallee).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        return formed.IsError ? formed.Error : EvalResult<IReadOnlyList<ResolvedArgumentAlgorithm>>.Ok(ResolvedSupply(formed.Value, sources));
    }

    // Each formed cell with its written source, in supply order: one direct array fill, so a builtin
    // call allocates no closure, delegate or LINQ iterator (PERF-ORD-1 F0360). `sources` is parallel
    // to `cells` (FormNeedSupply appends to both in lockstep); without it, every source is null.
    private static ResolvedArgumentAlgorithm[] ResolvedSupply(IReadOnlyList<NeedCell> cells, IReadOnlyList<Expr?>? sources = null)
    {
        var resolved = new ResolvedArgumentAlgorithm[cells.Count];
        for (var i = 0; i < resolved.Length; i++)
            resolved[i] = new ResolvedArgumentAlgorithm(null) { Cell = cells[i], Source = sources?[i] };
        return resolved;
    }

    // A collector's materialization needs only the RUN: its slice's cells and the run budget that
    // reserves the list. The closure therefore captures the budget, never the binding site's EvalCtx,
    // so a collector a deconstruction memo shares across consumers (OD-1) retains no consumer's context.
    // The list has exactly one item per cell of the slice, so its values are placed in ONE exactly sized
    // array that becomes the list (HandOverListResult, as for the collection builtins): no intermediate
    // List<Result> and no second copy. Implementation-only (November 2026). The cells are still demanded in
    // order, a failure still returns before the reservation, and the reservation still follows every
    // demand, with the same count.
    private static NeedCell CollectorCell(IReadOnlyList<NeedCell> slice, EvalCtx ctx)
    {
        var budget = ctx.Budget;
        async ValueTask<EvalResult<CountedResult>> Materialize(bool asynchronous)
        {
            FoldTrampoline.ForkHostScope();
            Result[] items = slice.Count == 0 ? [] : new Result[slice.Count];
            for (var i = 0; i < items.Length; i++)
            {
                var value = await DemandCell(slice[i], asynchronous).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
                // This cell constructs a list from subordinate computations. Keep their failures
                // nested in its completed outcome, leaving the element cells' outcomes unchanged.
                if (value.IsError) return NestMissingOutput(value.Error);
                items[i] = value.Value.Value;
            }
            return budget.TryReserveCollection(items.Length) is { } error
                ? error
                : HandOverListResult(items);
        }
        return new NeedCell(() => Materialize(false).GetAwaiter().GetResult(), () => Materialize(true),
            token: budget.CancellationToken, slice: slice, budget: budget);
    }

    // `Meta` (CallReference S1) marks a META capture: its name binds a Ready adapter holding the
    // supplied call's reference (ReferenceAdapterCell), reified when written traversal reaches it.
    // Lean: NeedPattern.metaRef.
    internal sealed record NeedPattern(
        string? Name = null, bool Collecting = false,
        IReadOnlyList<NeedPattern>? Children = null, bool List = false, Pattern? Literal = null, bool Unpacking = false, ParameterPattern? Original = null,
        bool Meta = false);

    // Translation preserves reference sharing and uses explicit post-order frames. The
    // structural preflight has already rejected cyclic patterns before evaluation begins.
    private static IReadOnlyList<NeedPattern> TranslateNeedPatterns<T>(IReadOnlyList<T> source,
        Func<T, IReadOnlyList<T>?> children, Func<T, IReadOnlyList<NeedPattern>?, NeedPattern> create) where T : class
    {
        if (source.Count == 0) return [];
        // A flat level translates each pattern on its own. Only a structural host-DAG node needs
        // the sharing memo below; a repeated capture node translated twice binds the same way.
        // A WIDE flat level keeps its binding shape with its records (WideNeedLevel), decided once.
        var structural = false;
        for (var i = 0; i < source.Count && !structural; i++) structural = children(source[i]) is not null;
        if (!structural)
        {
            var level = new NeedPattern[source.Count];
            for (var i = 0; i < level.Length; i++) level[i] = create(source[i], null);
            return level.Length > FlatUniqueNameBindingWidth ? new WideNeedLevel(level) : level;
        }
        var memo = new Dictionary<T, NeedPattern>(ReferenceEqualityComparer.Instance);
        var pending = new Stack<(T Pattern, bool Expanded)>();
        foreach (var root in source)
        {
            pending.Push((root, false));
            while (pending.TryPop(out var frame))
            {
                if (memo.ContainsKey(frame.Pattern)) continue;
                var nested = children(frame.Pattern);
                if (nested is null) { memo[frame.Pattern] = create(frame.Pattern, null); continue; }
                if (!frame.Expanded)
                {
                    pending.Push((frame.Pattern, true));
                    for (var i = nested.Count - 1; i >= 0; i--)
                        if (!memo.ContainsKey(nested[i])) pending.Push((nested[i], false));
                    continue;
                }
                memo[frame.Pattern] = create(frame.Pattern, nested.Select(child => memo[child]).ToArray());
            }
        }
        return source.Select(root => memo[root]).ToArray();
    }

    private static IReadOnlyList<NeedPattern> NeedParameterPatterns(IReadOnlyList<ParameterPattern> patterns)
        => TranslateNeedPatterns(patterns, ParameterPattern.StructuralItems,
            static (pattern, nested) => pattern switch
            {
                CaptureParameterPattern capture => new(capture.Name, capture.Kind == ParameterKind.Collecting, Original: pattern,
                    Meta: capture.Kind == ParameterKind.Meta),
                SequenceValueParameterPattern => new(Children: nested, Original: pattern),
                ListValueParameterPattern => new(Children: nested, List: true, Original: pattern),
                UnpackingParameterPattern => new(Children: nested, Unpacking: true, Original: pattern),
            });

    private static IReadOnlyList<NeedPattern> NeedClausePatterns(IReadOnlyList<Pattern> patterns)
        => TranslateNeedPatterns(patterns,
            static pattern => pattern switch { Pattern.SequenceValue group => group.Items, Pattern.ListValue group => group.Items, _ => null },
            static (pattern, nested) => pattern switch
            {
                Pattern.Bind binder => new(binder.Name, binder.ParameterKind == ParameterKind.Collecting),
                Pattern.SequenceValue => new(Children: nested),
                Pattern.ListValue => new(Children: nested, List: true),
                Pattern.LitInt or Pattern.LitString or Pattern.LitBool => new(Literal: pattern),
            });

    private static IReadOnlyList<NeedPattern> NeedClauseHead(Pattern pattern)
        => NeedClausePatterns(pattern is Pattern.SequenceValue group ? group.Items : [pattern]);

    // The binder reads the language's ONE supplied-slot rule (PatternLevelArity) over a
    // translated level. Lean keeps a binder-level twin, needMinimumSuppliedSlots /
    // needAcceptsCardinality, equal to it on every level the X-02 gate admits.
    private static PatternLevelArity NeedLevelArity(IReadOnlyList<NeedPattern> level)
    {
        for (var i = 0; i < level.Count; i++)
            if (level[i].Collecting) return new(level.Count, HasCollectingCapture: true);
        return new(level.Count, HasCollectingCapture: false);
    }

    private static int NeedMinimumSuppliedSlots(IReadOnlyList<NeedPattern> patterns)
        => NeedLevelArity(patterns).Minimum;

    private static bool NeedAcceptsCardinality(IReadOnlyList<NeedPattern> patterns, int supplied)
        => NeedLevelArity(patterns).Accepts(supplied);

    /// <summary>
    /// ALLOCATION of one ACCEPTED pattern level (VAR-02): the supplied cells the pattern at
    /// <paramref name="index"/> binds. That is ONE cell at <c>Start</c> (<c>Length</c> 1), or,
    /// for the level's first collecting capture <paramref name="collector"/> (-1 when none), the
    /// exact slice the fixed prefix and suffix leave over. This is pure index arithmetic. For every
    /// supply count <see cref="PatternLevelArity.Accepts"/> admits, every range lies inside the
    /// supply and each supplied cell falls in exactly one range, in written order. That holds
    /// whatever the level holds: a later collecting capture, which X-02 refuses before
    /// evaluation, takes one cell. Lean: <c>needSourceAt</c> / <c>needLevelSources</c>.
    /// </summary>
    internal static (int Start, int Length) NeedSourceRange(int patternCount, int collector, int supplied, int index)
    {
        var collected = supplied - patternCount + 1;
        return index == collector ? (index, collected)
            : (collector >= 0 && index > collector ? index + collected - 1 : index, 1);
    }

    /// <summary>
    /// THE ONE INSPECTING BINDER (NEED-04, PAT-10) behind its top-level CARDINALITY GATE. An
    /// unaccepted supply count is a clause family's non-match, and otherwise the binder's own
    /// <c>ArityMismatch</c> (the level's minimum against the complete supply count), decided before
    /// any demand. Lean: <c>bindNeedPatterns</c>, whose level runs <c>needCardinalityGate</c> first.
    /// The zero-supply binding uses it. Every other caller makes that one decision itself and then
    /// binds through <see cref="BindAcceptedNeedPatterns"/>. These are an ordinary call
    /// (<see cref="NeedCallArityError"/>), a user loop step (<c>LoopStateArityMismatch</c>) and a
    /// deconstruction (<see cref="BindNeedDeconstruction"/>), each reporting the rejection in its
    /// own shape. The family drivers decide per clause too, so no gate frame stays on the stack
    /// while a pattern demands a recursive argument.
    /// </summary>
    private static ValueTask<EvalResult<NeedEnv?>> BindNeedPatterns(
        IReadOnlyList<NeedPattern> patterns, IReadOnlyList<NeedCell> supply,
        EvalCtx ctx, bool asynchronous, bool family)
    {
        var arity = NeedLevelArity(patterns);
        return arity.Accepts(supply.Count)
            ? BindAcceptedNeedPatterns(patterns, supply, ctx, asynchronous, family)
            : new(family ? EvalResult<NeedEnv?>.Ok(null) : new EvalError.ArityMismatch(arity.Minimum, supply.Count));
    }

    /// <summary>
    /// Widest flat level <see cref="IsFlatUniqueNameLevel"/> checks pairwise; a wider one binds directly only as its
    /// translation's <see cref="WideNeedLevel"/> of distinct names, and otherwise takes the general path.
    /// </summary>
    internal const int FlatUniqueNameBindingWidth = 16;

    /// <summary>
    /// The binder's direct path for a FLAT LEVEL OF UNIQUE PLAIN NAMES (two to
    /// <see cref="FlatUniqueNameBindingWidth"/> patterns, each a plain name: not collecting, not META,
    /// no children, no literal; the names pairwise distinct by ordinal comparison, checked without
    /// allocating): pattern <c>i</c> binds supplied cell <c>i</c>, in written order, and nothing is
    /// demanded or projected. <see cref="IsFlatUniqueNameLevel"/> recognizes such a level; every other
    /// level takes the general path. The caller has accepted the supply count, which for such a level
    /// is exactly the pattern count.
    /// <para>EQUIVALENCE with the general path on such a level: every name counts once, so no group
    /// forms and no cell is inspected; <c>PushLevel</c> pushes the patterns last-first, so the pops
    /// visit them in written order, each storing <c>bound[name_i] = supply[i]</c> into a dictionary
    /// that is only ever added to; and an add-only dictionary enumerates in insertion order, so the
    /// copied environment is <c>(name_i, supply[i])</c> in written order — exactly this array. Both
    /// return a fresh array per call. Pinned by <c>OrdinaryCallBindingAllocationTests</c>.</para>
    /// <para>A WIDER level of distinct names, which may hold one collector, binds through
    /// <see cref="WideDistinctNameBindings"/>: its shape was decided once with its translation
    /// (<see cref="WideNeedLevel"/>), so it is not checked pairwise here.</para>
    /// </summary>
    private static (string Name, NeedCell Cell)[] FlatUniqueNameBindings(IReadOnlyList<NeedPattern> patterns, IReadOnlyList<NeedCell> supply, in EvalCtx ctx)
    {
        if (patterns is WideNeedLevel wide)
            return WideDistinctNameBindings(wide, supply, in ctx);
        var env = new (string Name, NeedCell Cell)[patterns.Count];
        for (var i = 0; i < env.Length; i++)
            env[i] = (patterns[i].Name!, supply[i]);
        return env;
    }

    /// <summary>
    /// Whether <see cref="FlatUniqueNameBindings"/> binds this level (allocation-free). A level wider than
    /// <see cref="FlatUniqueNameBindingWidth"/> is one when its translation decided it a level of distinct names
    /// (<see cref="WideLevelShape.DistinctNames"/>); the caller's cardinality gate has accepted the supply count.
    /// </summary>
    private static bool IsFlatUniqueNameLevel(IReadOnlyList<NeedPattern> patterns, IReadOnlyList<NeedCell> supply)
    {
        var count = patterns.Count;
        if (count > FlatUniqueNameBindingWidth)
            return patterns is WideNeedLevel { Shape: WideLevelShape.DistinctNames };
        if (count < 2 || supply.Count != count)
            return false;
        for (var i = 0; i < count; i++)
        {
            var pattern = patterns[i];
            if (pattern.Name is not { } name || pattern.Collecting || pattern.Meta || pattern.Children is not null || pattern.Literal is not null)
                return false;
            for (var j = 0; j < i; j++)
                if (string.Equals(patterns[j].Name, name, StringComparison.Ordinal))
                    return false;
        }
        return true;
    }

    /// <summary>
    /// The ordinary call's direct path for a FLAT PLAIN CAPTURE HEAD (2026-11 allocation
    /// attribution): at most <see cref="FlatUniqueNameBindingWidth"/> stored patterns, each a plain
    /// capture (<see cref="ParameterKind.Normal"/>: not collecting, not META), their names pairwise
    /// distinct by ordinal comparison, and exactly as many supplied cells. Pattern <c>i</c> binds
    /// supplied cell <c>i</c>, in written order; nothing is demanded or projected. Returns
    /// <c>null</c> for every other head and every other supply count: the caller then translates
    /// the patterns and binds as before, its cardinality report included.
    /// <para>The stored list is read on every call and nothing derived from it is kept, so a host
    /// that edits its caller-owned pattern list between calls is observed exactly as the translated
    /// path observes it.</para>
    /// <para>EQUIVALENCE with the translated path on such a head: <see cref="NeedParameterPatterns"/>
    /// maps capture <c>i</c> to the plain name pattern <c>i</c>; a level without a collecting capture
    /// accepts exactly its own count; and <see cref="BindAcceptedNeedPatterns"/> then binds no pattern
    /// as the empty environment, one name as the one-binding environment, and two or more unique
    /// names through <see cref="FlatUniqueNameBindings"/> — the environments built here, in the same
    /// shapes. Pinned by <c>FlatCaptureHeadBindingTests</c>.</para>
    /// </summary>
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static NeedEnv? BindFlatCaptureHead(IReadOnlyList<ParameterPattern> patterns, IReadOnlyList<NeedCell> supply)
    {
        var count = patterns.Count;
        if (count > FlatUniqueNameBindingWidth || supply.Count != count)
            return null;
        for (var i = 0; i < count; i++)
        {
            if (patterns[i] is not CaptureParameterPattern { Kind: ParameterKind.Normal, Name: { } name })
                return null;
            for (var j = 0; j < i; j++)
                if (string.Equals(((CaptureParameterPattern)patterns[j]).Name, name, StringComparison.Ordinal))
                    return null;
        }
        if (count == 0) return [];
        if (count == 1) return [(((CaptureParameterPattern)patterns[0]).Name, supply[0])];
        var env = new (string Name, NeedCell Cell)[count];
        for (var i = 0; i < env.Length; i++)
            env[i] = (((CaptureParameterPattern)patterns[i]).Name, supply[i]);
        return env;
    }

    /// <summary>
    /// Whether a clause head is a FLAT LITERAL LEVEL (allocation-free): one to
    /// <see cref="FlatUniqueNameBindingWidth"/> patterns, at least one a literal, every other a plain
    /// unique name (not collecting, not META, no children); the supply count equals the pattern
    /// count. Only clause heads carry literal patterns (<see cref="NeedClausePatterns"/>), so only the
    /// family drivers ask. Such a head binds through <see cref="BindFlatLiteralHead"/>. A WIDER head is
    /// one when its translation decided it that shape (<see cref="WideNeedLevel"/>,
    /// <see cref="WideLevelShape.DistinctNamesWithLiterals"/>), once, with one set of its names instead of the
    /// pairwise check.
    /// </summary>
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static bool IsFlatLiteralHead(IReadOnlyList<NeedPattern> patterns, IReadOnlyList<NeedCell> supply)
    {
        var count = patterns.Count;
        if (count > FlatUniqueNameBindingWidth)
            return supply.Count == count && patterns is WideNeedLevel { Shape: WideLevelShape.DistinctNamesWithLiterals };
        if (count == 0 || supply.Count != count)
            return false;
        var literal = false;
        for (var i = 0; i < count; i++)
        {
            var pattern = patterns[i];
            if (pattern.Collecting || pattern.Meta || pattern.Children is not null)
                return false;
            if (pattern.Literal is not null)
            {
                if (pattern.Name is not null) return false;
                literal = true;
                continue;
            }
            if (pattern.Name is not { } name)
                return false;
            for (var j = 0; j < i; j++)
                if (string.Equals(patterns[j].Name, name, StringComparison.Ordinal))
                    return false;
        }
        return literal;
    }

    /// <summary>
    /// The family binder's direct path for a FLAT LITERAL LEVEL (<see cref="IsFlatLiteralHead"/>):
    /// pattern <c>i</c> reads supplied cell <c>i</c>, in written order; a literal demands its cell
    /// and matches it (<see cref="MatchLiteralPattern"/>), a name transports its cell undemanded.
    /// A demand or comparison failure is the binding's error, a literal mismatch its non-match.
    /// <para>EQUIVALENCE with the general path of <see cref="BindAcceptedNeedPatterns"/> on such a
    /// level: every name counts once, so no group forms; <c>PushLevel</c> pushes the patterns
    /// last-first with cell <c>i</c> for pattern <c>i</c>, so the pops visit them in written order,
    /// a name storing <c>bound[name] = cell</c> into an add-only dictionary and a literal demanding,
    /// matching and returning the same error or non-match at the same point; on success the env is
    /// the names with their cells in insertion (written) order, exactly this array. The path
    /// allocates only that array (none for an all-literal head). It also holds no binder state
    /// machine while a literal demands a recursive argument.</para>
    /// </summary>
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static EvalResult<NeedEnv?> BindFlatLiteralHead(IReadOnlyList<NeedPattern> patterns, IReadOnlyList<NeedCell> supply, in EvalCtx ctx)
    {
        var names = 0;
        for (var i = 0; i < patterns.Count; i++)
        {
            if (patterns[i].Literal is not { } literal) { names++; continue; }
            var outcome = supply[i].Demand();
            if (outcome.IsError) return outcome.Error;
            var matched = MatchLiteralPattern(literal, outcome.Value.Value, ctx);
            if (matched.IsError) return matched.Error;
            if (!matched.Value) return EvalResult<NeedEnv?>.Ok(null);
        }
        return EvalResult<NeedEnv?>.Ok(FlatLiteralHeadBindings(patterns, supply, names));
    }

    /// <summary>MIRROR OF <see cref="BindFlatLiteralHead"/> — keep in lock-step.</summary>
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static async ValueTask<EvalResult<NeedEnv?>> BindFlatLiteralHeadAsync(IReadOnlyList<NeedPattern> patterns, IReadOnlyList<NeedCell> supply, EvalCtx ctx)
    {
        var names = 0;
        for (var i = 0; i < patterns.Count; i++)
        {
            if (patterns[i].Literal is not { } literal) { names++; continue; }
            var outcome = await supply[i].DemandAsync().ConfigureAwait(FoldTrampoline.CaptureFoldContext);
            if (outcome.IsError) return outcome.Error;
            var matched = MatchLiteralPattern(literal, outcome.Value.Value, ctx);
            if (matched.IsError) return matched.Error;
            if (!matched.Value) return EvalResult<NeedEnv?>.Ok(null);
        }
        return EvalResult<NeedEnv?>.Ok(FlatLiteralHeadBindings(patterns, supply, names));
    }

    private static (string Name, NeedCell Cell)[] FlatLiteralHeadBindings(IReadOnlyList<NeedPattern> patterns, IReadOnlyList<NeedCell> supply, int names)
    {
        if (names == 0) return [];
        var env = new (string Name, NeedCell Cell)[names];
        var next = 0;
        for (var i = 0; i < patterns.Count; i++)
            if (patterns[i].Name is { } name)
                env[next++] = (name, supply[i]);
        return env;
    }

    /// <summary>
    /// The inspecting binder over a supply whose count its top-level patterns ACCEPT. The caller's
    /// cardinality gate has already decided that count, either <see cref="BindNeedPatterns"/> or a
    /// caller's own shaped report, so allocation here never re-checks it. Each structural level's
    /// own gate stays here, exactly once per level. Patterns traverse in written order, depth
    /// first: a unique plain name transports its cell (a flat level of unique plain names binds
    /// directly, <see cref="FlatUniqueNameBindings"/>, and so does a wider flat level of distinct names
    /// whose translation decided it once, <see cref="WideDistinctNameBindings"/>); every occurrence of a repeated name projects
    /// its cell's CALLABLE when reached and demands VALUE only as NEED-04's group-aware rule requires
    /// (a value-only contribution, or a callable one once its group has a data anchor; Lean
    /// <c>NeedBinder.bindName</c>); a literal or a structural pattern demands its cell when reached;
    /// and a collecting capture binds a lazy exact slice.
    /// <paramref name="occurrences"/>, when the caller knows them, are the supply's WRITTEN slots at
    /// this call (parallel to <paramref name="supply"/>; an opened spread's items keep their original
    /// sources when known, otherwise <c>null</c>):
    /// diagnostic identity only, read solely to position a META capture refusal (META-DIAG-2).
    /// </summary>
    private static async ValueTask<EvalResult<NeedEnv?>> BindAcceptedNeedPatterns(
        IReadOnlyList<NeedPattern> patterns, IReadOnlyList<NeedCell> supply,
        EvalCtx ctx, bool asynchronous, bool family, IReadOnlyList<Expr?>? occurrences = null)
    {
        FoldTrampoline.ForkHostScope();
        // Empty and single-name heads, and a flat level of unique plain names, need no traversal
        // metadata. These are the same non-inspecting binding rules as the general work-stack path.
        if (patterns.Count == 0) return EvalResult<NeedEnv?>.Ok([]);
        if (patterns.Count == 1 && patterns[0].Name is { } onlyName)
        {
            if (patterns[0].Meta)
            {
                var adapter = CaptureMeta(onlyName, supply[0], Occurrence(occurrences, 0), ctx);
                return adapter.IsError ? adapter.Error : EvalResult<NeedEnv?>.Ok([(onlyName, adapter.Value)]);
            }
            return EvalResult<NeedEnv?>.Ok([(onlyName, patterns[0].Collecting ? CollectorCell(supply.ToArray(), ctx) : supply[0])]);
        }
        // No local here: the async state machine of this binder stays the size it was. A wider flat level of
        // distinct names binds as directly (WideNeedLevel), through the same statement, so the frame does too.
        if (IsFlatUniqueNameLevel(patterns, supply))
            return EvalResult<NeedEnv?>.Ok(FlatUniqueNameBindings(patterns, supply, in ctx));

        // Multiplicity is only zero/one/many. Visit a shared pattern node at most twice,
        // so a host DAG cannot expand into exponentially many paths before binding.
        var names = new Dictionary<string, int>(StringComparer.Ordinal);
        var visits = new Dictionary<NeedPattern, int>(ReferenceEqualityComparer.Instance);
        var counting = new Stack<NeedPattern>(patterns);
        while (counting.TryPop(out var pattern))
        {
            var seen = visits.GetValueOrDefault(pattern);
            if (seen == 2) continue;
            visits[pattern] = seen + 1;
            if (pattern.Name is { } name) names[name] = Math.Min(2, names.GetValueOrDefault(name) + 1);
            else if (pattern.Children is { } children)
                foreach (var child in children) counting.Push(child);
        }
        var bound = new Dictionary<string, NeedCell>(StringComparer.Ordinal);
        // NEED-04 (group-aware): the binder-local agreement state of each REPEATED name, created at
        // its first occurrence and discarded with this activation (never a binding, a value or a
        // cell). Lean: `RepeatedGroup` / `NeedBindState.groups`.
        Dictionary<string, RepeatedGroup>? groups = null;
        // A top-level item keeps its supply slot (only a top-level capture can be META); -1 otherwise.
        var pending = new Stack<(NeedPattern Pattern, NeedCell Cell, int Slot)>();
        // ONE charged comparison session per binder activation, created by the first repeated-name
        // comparison with structural work (SEC-02-FU): this head's agreements share its verdicts.
        Result.ValueSemanticComparer? repeatedValues = null;
        EvalResult<NeedEnv?> Mismatch(EvalError error)
            => family ? EvalResult<NeedEnv?>.Ok(null) : error;

        // Allocation of an ACCEPTED level (NeedSourceRange), pushed last-first so the pop
        // order is the written left-to-right order. `positionList` (issue #207): the level is an
        // argument view's positions, whose collector binds the LIST of its positions
        // (PositionListCell) and forces none of them.
        void PushLevel(IReadOnlyList<NeedPattern> level, IReadOnlyList<NeedCell> cells, bool topLevel = false, bool positionList = false)
        {
            var collector = -1;
            for (var i = 0; i < level.Count; i++) if (level[i].Collecting) { collector = i; break; }
            for (var i = level.Count - 1; i >= 0; i--)
            {
                var (start, length) = NeedSourceRange(level.Count, collector, cells.Count, i);
                NeedCell cell;
                var slot = -1;
                if (i == collector)
                {
                    var slice = new NeedCell[length];
                    for (var j = 0; j < length; j++) slice[j] = cells[start + j];
                    cell = positionList ? PositionListCell(slice, ctx.Budget) : CollectorCell(slice, ctx);
                }
                else
                {
                    cell = cells[start];
                    if (topLevel) slot = start;
                }
                pending.Push((level[i], cell, slot));
            }
        }

        PushLevel(patterns, supply, topLevel: true);
        while (pending.TryPop(out var item))
        {
            var (pattern, cell, slot) = item;
            // A META capture (CallReference S1) is reached in WRITTEN order like every pattern
            // (NEED-04): it reifies its supplied cell into a fresh Ready adapter — demanding
            // nothing, a non-plan cell refusing (named by the parameter, META-DIAG-1) — and binds
            // the name to that adapter.
            if (pattern.Meta)
            {
                var adapter = CaptureMeta(pattern.Name!, cell, Occurrence(occurrences, slot), ctx);
                if (adapter.IsError) return adapter.Error;
                cell = adapter.Value;
            }
            if (pattern.Name is { } name)
            {
                if (names[name] > 1)
                {
                    // NEED-04 (group-aware, ALIAS-UNIFY-1): at EVERY occurrence of a repeated name,
                    // the first included, the cell's CALLABLE is projected first — a projection
                    // failure is its own error, never absence (META-S3-0b: the async binder awaits
                    // the projection's outcome directly).
                    groups ??= new Dictionary<string, RepeatedGroup>(StringComparer.Ordinal);
                    if (!groups.TryGetValue(name, out var group))
                        groups.Add(name, group = new RepeatedGroup());
                    var projected = asynchronous ? await cell.ProjectCallableAsync().ConfigureAwait(FoldTrampoline.CaptureFoldContext) : cell.ProjectCallable();
                    if (projected.IsError) return projected.Error;
                    if (projected.Value is { } identity)
                    {
                        // A callable-bearing contribution: its STRUCTURAL identity against the group's
                        // first one, before any VALUE demand.
                        if (group.Identity is { } earlier && !SameRepeatedCallableIdentity(earlier, identity))
                            return Mismatch(new EvalError.TypeMismatch("Repeated bind equality requires the same callable identity"));
                        if (group.HasAnchor)
                        {
                            // Once the group has a data anchor, its own counted VALUE must agree.
                            var own = await DemandWhole(cell, ctx, asynchronous).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
                            if (own.IsError) return own.Error;
                            var agreed = RepeatedCountedValueAgrees(ref repeatedValues, group.Anchor, own.Value, ctx);
                            if (agreed.IsError) return agreed.Error;
                            if (!agreed.Value)
                                return Mismatch(new EvalError.WithContext(RepeatedParameterContext(name), new EvalError.BadArity()));
                        }
                        else
                        {
                            // Without an anchor its VALUE is NOT demanded: it waits as an obligation.
                            (group.Pending ??= []).Add(cell);
                        }
                        // The group's FIRST callable contribution is the representative.
                        if (group.Identity is null)
                        {
                            group.Identity = identity;
                            bound[name] = cell;
                        }
                        continue;
                    }

                    // A value-only contribution demands its own counted VALUE — the WHOLE value
                    // (issue #204): agreement compares it, so a list evaluated on demand is
                    // materialized first.
                    var value = await DemandWhole(cell, ctx, asynchronous).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
                    if (value.IsError) return value.Error;
                    if (group.HasAnchor)
                    {
                        var agreed = RepeatedCountedValueAgrees(ref repeatedValues, group.Anchor, value.Value, ctx);
                        if (agreed.IsError) return agreed.Error;
                        if (!agreed.Value)
                            return Mismatch(new EvalError.WithContext(RepeatedParameterContext(name), new EvalError.BadArity()));
                        continue;
                    }

                    // The group's first value-only contribution is its ANCHOR: every pending callable
                    // contribution's own counted VALUE is checked against it, in occurrence order,
                    // and the first failure or disagreement ends the binding.
                    group.Anchor = value.Value;
                    group.HasAnchor = true;
                    if (group.Pending is { } waiting)
                    {
                        group.Pending = null;
                        foreach (var earlier in waiting)
                        {
                            var own = await DemandWhole(earlier, ctx, asynchronous).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
                            if (own.IsError) return own.Error;
                            var agreed = RepeatedCountedValueAgrees(ref repeatedValues, value.Value, own.Value, ctx);
                            if (agreed.IsError) return agreed.Error;
                            if (!agreed.Value)
                                return Mismatch(new EvalError.WithContext(RepeatedParameterContext(name), new EvalError.BadArity()));
                        }
                    }
                    // The first value-only contribution is the representative only when no callable
                    // contribution came first.
                    bound.TryAdd(name, cell);
                    continue;
                }
                bound[name] = cell;
                continue;
            }
            var outcome = asynchronous ? await cell.DemandAsync().ConfigureAwait(FoldTrampoline.CaptureFoldContext) : cell.Demand();
            if (outcome.IsError) return outcome.Error;
            // THE UNPACKING RECEIVER OVER AN ARGUMENT VIEW (issue #207, Q-84): a head that is exactly
            // the unpacking receiver, over the one cell whose VALUE is `R.Arguments`, reads the view
            // as the list of its effective argument positions (the plan's ONE sticky supply, as
            // `count(V)` reads it: route resolution and an explicit spread run here, no ordinary
            // argument VALUE does). The list branch below then checks the cardinality and binds the
            // targets to those positions. No local is added: the opened list replaces the outcome.
            // A receiver that is not the whole head (a host-built tree only) keeps the view as one
            // item, as Lean does. Lean: `EvalBody.unpackedHead` (`unpackingHead?`).
            if (pattern.Unpacking && slot == 0 && patterns.Count == 1 && IsArgumentView(outcome.Value.Value))
            {
                outcome = asynchronous
                    ? await ArgumentViewPositionListAsync((Result.CallReference)outcome.Value.Value, ctx).ConfigureAwait(FoldTrampoline.CaptureFoldContext)
                    : ArgumentViewPositionList((Result.CallReference)outcome.Value.Value, ctx);
                if (outcome.IsError) return outcome.Error;
            }
            var inspected = outcome.Value.Value;
            if (pattern.Literal is { } literal)
            {
                var matched = MatchLiteralPattern(literal, inspected, ctx);
                if (matched.IsError) return matched.Error;
                if (!matched.Value)
                    return EvalResult<NeedEnv?>.Ok(null);
                continue;
            }
            if ((pattern.Unpacking || pattern.List) && inspected is Result.ListValue { Lazy: { } positions })
            {
                // A LIST EVALUATED ON DEMAND (issue #204): a list pattern and the unpacking
                // receiver check its kind and its cardinality — every position is FOUND, none is
                // read — before any field, and bind the nested level to the list's own positions.
                if (await positions.Discover(LazyList.Everything, asynchronous).ConfigureAwait(FoldTrampoline.CaptureFoldContext) is { } discoveryFailure)
                    return discoveryFailure;
                var found = positions.Discovered;
                var positionArity = NeedLevelArity(pattern.Children!);
                if (!positionArity.Accepts(found))
                    return family ? EvalResult<NeedEnv?>.Ok(null) : pattern.Unpacking
                        ? new EvalError.ArityMismatch(positionArity.Minimum, found)
                        : StructuralPatternArityMismatch(pattern.Original!, positionArity.Minimum, found);
                var positionCells = new NeedCell[found];
                for (var position = 0; position < found; position++)
                    positionCells[position] = PositionCell(positions.Slot(position), ctx.Budget);
                PushLevel(pattern.Children!, positionCells, positionList: positions is ArgumentViewPositions);
                continue;
            }

            var items = pattern.Unpacking ? inspected.SpreadItems() : pattern.List ? inspected.ListPatternItems() : inspected.SequencePatternItems();
            if (items is null)
                return family ? EvalResult<NeedEnv?>.Ok(null) : StructuralPatternKindMismatch(pattern.Original!, inspected);
            // The nested level's ONE cardinality gate (Lean: needCardinalityGate in bindNeedOne).
            // The unpacking receiver's mismatch stays the plain ArityMismatch its deconstruction
            // reports; a written structural pattern's mismatch names that pattern.
            var arity = NeedLevelArity(pattern.Children!);
            if (!arity.Accepts(items.Count))
                return family ? EvalResult<NeedEnv?>.Ok(null) : pattern.Unpacking
                    ? new EvalError.ArityMismatch(arity.Minimum, items.Count)
                    : StructuralPatternArityMismatch(pattern.Original!, arity.Minimum, items.Count);
            PushLevel(pattern.Children!, items.Select(value => NeedCell.Ready(new(value, value.ValueCount()))).ToArray());
        }
        // The dictionary's own (struct) enumeration order, as before, without a LINQ iterator and a
        // boxed enumerator per binding (PERF-ORD-1).
        var env = new (string Name, NeedCell Cell)[bound.Count];
        var next = 0;
        foreach (var (boundName, boundCell) in bound) env[next++] = (boundName, boundCell);
        return EvalResult<NeedEnv?>.Ok(env);
    }

    private static async ValueTask<EvalResult<IReadOnlyDictionary<string, NeedCell>>> BindNeedDeconstruction(
        Algorithm.User helper, OutputBundle arguments, EvalCtx ctx, ValEnv values, bool asynchronous)
    {
        FoldTrampoline.ForkHostScope();
        ctx.Observations?.RecordDeconstructionFullBind();
        var supply = await FormNeedSupply(arguments, ctx, values, asynchronous).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (supply.IsError) return supply.Error;
        // The helper's cardinality comes first, before any demand (NEED-05). A parser helper takes
        // its one right-hand side, so only a host-modified helper can be refused here.
        var patterns = NeedParameterPatterns(helper.ParameterPatterns);
        var arity = NeedLevelArity(patterns);
        if (!arity.Accepts(supply.Value.Count))
            return DeconstructionArityMismatch(helper, new EvalError.ArityMismatch(arity.Minimum, supply.Value.Count));
        // The right-hand side's OWN failure belongs to the written right-hand side, never to the
        // assignment pattern. Demanding the one supplied cell before the binder raises that
        // failure unwrapped (pinned by DeconstructionBindingTests). For a parser helper, every
        // ArityMismatch the binder returns afterwards is then its own unpacking-level mismatch:
        // its demand of the cell is a memo hit, and the targets are names.
        if (supply.Value.Count == 1)
        {
            var inspected = await DemandCell(supply.Value[0], asynchronous).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
            // The right-hand side is a SUBORDINATE computation of every target it unpacks into
            // (Q-36; Lean: the helper call's binder). Its own missing output keeps its blame, so the
            // target's read names the target exactly as an ordinary assignment's does (F3 parity).
            if (inspected.IsError) return NestDeconstructionSourceFailure(inspected.Error);
            // An ARGUMENT VIEW right-hand side (issue #207) is unpacked into its positions, so its
            // supply is prepared here for the same reason: a route or spread failure of the captured
            // call belongs to the right-hand side, never to the assignment pattern's count. The
            // binder's own preparation afterwards reads the plan's recorded outcome.
            if (IsArgumentView(inspected.Value.Value))
            {
                inspected = asynchronous
                    ? await ArgumentViewPositionListAsync((Result.CallReference)inspected.Value.Value, ctx).ConfigureAwait(FoldTrampoline.CaptureFoldContext)
                    : ArgumentViewPositionList((Result.CallReference)inspected.Value.Value, ctx);
                if (inspected.IsError) return NestDeconstructionSourceFailure(inspected.Error);
            }
        }
        var bindings = await BindAcceptedNeedPatterns(patterns, supply.Value, ctx, asynchronous, family: false).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (bindings.IsError)
            return bindings.Error is EvalError.ArityMismatch shape ? DeconstructionArityMismatch(helper, shape) : NestDeconstructionSourceFailure(bindings.Error);
        // The bound cells by binding name: each target projects the binding its own output reads.
        var bound = bindings.Value!;
        var byName = new Dictionary<string, NeedCell>(bound.Count, StringComparer.Ordinal);
        for (var i = 0; i < bound.Count; i++)
            byName.Add(bound[i].Name, bound[i].Cell);
        return EvalResult<IReadOnlyDictionary<string, NeedCell>>.Ok(byName);
    }

    // A deconstruction's OWN cardinality failure, named by its assignment pattern.
    private static EvalError DeconstructionArityMismatch(Algorithm.User helper, EvalError.ArityMismatch shape)
        => new EvalError.WithContext(new DeconstructionBindingContext(SafeReadOnlyCollection.Over(helper.Parameters.Select(parameter => parameter.DisplayName).ToArray()),
            helper.Parameters.Any(parameter => parameter.Kind == ParameterKind.Collecting)), shape);

    internal static EvalCtx LoopNeedBindingContext(EvalCtx ctx, IReadOnlyList<string> names, IReadOnlyList<NeedCell> cells)
        => WithNeedBindings(ctx, names.Select((name, index) => (name, cells[index])).ToArray(), names);

    /// <summary>
    /// A LOOP STEP IS AN ORDINARY CALLABLE INVOKED OVER THE CURRENT STATE SUPPLY (LOOP-08, Q-23 decided
    /// October 2026). The state slots are already a formed supply — Model-C cells, never re-opened,
    /// re-counted or demanded here — and the step is invoked on them by the callable's OWN ordinary
    /// machinery; the loop specializes only the RECEIVER: it reads the invocation as a ROW SUPPLY (the
    /// next state, LOOP-03) instead of as the call's one value. The receiver also fixes the ORDER in
    /// which a step body's rows are formed: <c>repeat</c> forms them left to right
    /// (<see cref="EvalAlgOutputSlots"/>); a <c>while</c> round (<paramref name="conditionFirst"/>)
    /// discovers its continuation flag first and forms the remaining rows only after a <c>true</c>
    /// verdict (<see cref="EvalWhileVerdictSlots"/>, LOOP-06), returning <c>null</c> for a
    /// <c>false</c> verdict and the next state otherwise. A <c>repeat</c> round never returns
    /// <c>null</c>.
    /// <list type="bullet">
    /// <item>A user algorithm (also a block, a Math member and a host operation, which are user-shaped)
    /// keeps its prepared loop binding: cardinality as the loop-state <see cref="LoopStateBindingContext"/>
    /// failure, the ONE inspecting binder, then its written rows (<see cref="EvalAlgOutputSlots"/>).</item>
    /// <item>A clause family is dispatched by the ordinary family dispatcher
    /// (<see cref="BindNeedFamilySupply"/>: cardinality, clause order, inspecting patterns where a
    /// successful mismatch tries the next clause and a runtime failure aborts, <c>NoMatchingBranch</c>,
    /// selected-branch materialization and activation); the selected clause's rows are the supply.</item>
    /// <item>A builtin runs through its ordinary argument roles (<see cref="ApplyBuiltinCountedResolved"/>,
    /// the callback arm's own route); it has no written rows, so its ONE result value is ONE non-spread
    /// row — <c>()</c> and collections included — never re-counted into zero or several slots; for
    /// <c>while</c> that one row is both the flag and the candidate state (<see cref="WhileVerdictOfSupply"/>).
    /// Each argument keeps its state cell's WRITTEN slot (<paramref name="stateSources"/>, parallel to
    /// <paramref name="state"/>; <see cref="ResolvedArgumentAlgorithm.Source"/>): the first round runs over the
    /// captured call's own cells, so its arguments are the ones the direct call <c>Step(args)</c> builds and
    /// a failing VALUE demand is the direct call's failure (ARGUMENT BLAME). A later round's Ready cells have
    /// no written slot (<c>null</c>).</item>
    /// </list>
    /// A family's or builtin's failure is its ordinary invocation failure under the step's own call
    /// frame; the loop adds only its outer frame. Nothing here charges a step or enters an invocation
    /// level: the round kernel (<see cref="RunGenericLoopRounds"/>) charges one step per round, and a
    /// loop-step invocation stays outside the depth protocol for every callable shape, as it always was
    /// for user steps. A binder and the family dispatcher read the cells alone, so the written slots cost
    /// a user or family step nothing. Lean: <c>runNeedStepSlots</c> over a sourced supply
    /// (<c>runNeedStepWith</c>).
    /// </summary>
    private static async ValueTask<EvalResult<IReadOnlyList<Result>?>> InvokeLoopStepSupply(
        Algorithm step, PreparedGenericLoopStep prepared, IReadOnlyList<NeedCell> state, IReadOnlyList<Expr?>? stateSources,
        EvalCtx ctx, ValEnv values, string loopName, CallDiagnosticName stepName, bool conditionFirst, bool asynchronous)
    {
        FoldTrampoline.ForkHostScope();
        switch (step)
        {
            case Algorithm.User:
            {
                var patterns = prepared.NeedPatterns;
                var arity = NeedLevelArity(patterns);
                if (!arity.Accepts(state.Count))
                    return LoopStateArityMismatch(prepared.BindingContract, arity.Minimum, state.Count, loopName);
                var bindings = await BindAcceptedNeedPatterns(patterns, state, ctx, asynchronous, family: false).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
                if (bindings.IsError) return bindings.Error;
                var names = prepared.BindingContract.ParameterNames;
                var stepCtx = WithNeedBindings(ctx, bindings.Value!, names);
                var stepValues = ShadowValEnv(values, names);
                return await ReadLoopStepRows(step, stepCtx, stepValues, names, conditionFirst, asynchronous).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
            }
            case Algorithm.Conditional:
            {
                var matched = asynchronous
                    ? await BindNeedFamilySupply(step, state, ctx, values, stepName).ConfigureAwait(FoldTrampoline.CaptureFoldContext)
                    : BindNeedFamilySupplyCounted(step, state, ctx, values, stepName);
                if (matched.IsError) return WithCallCtx<IReadOnlyList<Result>?>(stepName, ctx, matched.Error);
                var activation = matched.Value;
                return WithCallCtx(stepName, ctx,
                    await ReadLoopStepRows(activation.Body, activation.Context, activation.Values, null, conditionFirst, asynchronous).ConfigureAwait(FoldTrampoline.CaptureFoldContext));
            }
            case Algorithm.Builtin(var builtin):
            {
                // One written slot per state cell, or none at all: a partial list would blame the wrong slot.
                if (stateSources is not null && stateSources.Count != state.Count)
                    throw new InvalidOperationException(
                        $"A loop state of {state.Count} cell(s) carries {stateSources.Count} written slot(s).");
                // Indexed, without LINQ (PERF-ORD-1).
                var supplied = new ResolvedArgumentAlgorithm[state.Count];
                for (var i = 0; i < supplied.Length; i++)
                    supplied[i] = new ResolvedArgumentAlgorithm(null) { Cell = state[i], Source = stateSources?[i] };
                var result = NestMissingOutput(asynchronous
                    ? await ApplyBuiltinCountedResolvedAsync(builtin, supplied, ctx, values).ConfigureAwait(FoldTrampoline.CaptureFoldContext)
                    : ApplyBuiltinCountedResolved(builtin, supplied, ctx, values));
                if (result.IsError) return WithCallCtx<IReadOnlyList<Result>?>(stepName, ctx, result.Error);
                // A `map` / `filter` stage this step built reports its later steps under the step's
                // own call, as a written call's stage does (lazy collections, issue #204).
                if (FreshStage(result) is { Site: null } stage)
                    stage.NoteSiteFrame(stepName, null, ctx);
                return conditionFirst
                    ? WhileVerdictOfSupply([result.Value.Value])
                    : EvalResult<IReadOnlyList<Result>?>.Ok([result.Value.Value]);
            }
            case Algorithm.Alias alias:
            {
                // A safety net out of line, as in every ordinary dispatcher: the loop normalizes a
                // projected alias step to its target once, which is invoked exactly as when written
                // directly (FWD-02, M4★).
                var target = asynchronous
                    ? await ResolveAliasTargetAsync(alias, ctx).ConfigureAwait(FoldTrampoline.CaptureFoldContext)
                    : ResolveAliasTarget(alias, ctx);
                if (target.IsError) return target.Error;
                return await InvokeLoopStepSupply(target.Value, PrepareUserLoopStep(target.Value, ctx), state, stateSources, ctx, values,
                    loopName, stepName, conditionFirst, asynchronous).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
            }
        }

        // A statement-form dispatch over the closed Algorithm hierarchy: the compiler cannot prove it
        // exhaustive, so an unhandled variant fails loudly rather than becoming a silent non-step.
        throw new InvalidOperationException($"Unhandled loop-step callable shape '{step.GetType().Name}'.");
    }

    /// <summary>
    /// The receiver's reading of an activated step body's rows: the <c>while</c> verdict reader or the
    /// <c>repeat</c> supply reader, each with its async mirror.
    /// </summary>
    private static async ValueTask<EvalResult<IReadOnlyList<Result>?>> ReadLoopStepRows(
        Algorithm body, EvalCtx ctx, ValEnv values, IReadOnlyList<string>? parameterNames, bool conditionFirst, bool asynchronous)
    {
        FoldTrampoline.ForkHostScope();
        if (conditionFirst)
        {
            return asynchronous
                ? await EvalWhileVerdictSlotsAsync(body, ctx, values, parameterNames).ConfigureAwait(FoldTrampoline.CaptureFoldContext)
                : EvalWhileVerdictSlots(body, ctx, values, parameterNames);
        }

        var supply = asynchronous
            ? await EvalAlgOutputSlotsAsync(body, ctx, values, parameterNames).ConfigureAwait(FoldTrampoline.CaptureFoldContext)
            : EvalAlgOutputSlots(body, ctx, values, parameterNames);
        return supply.IsError ? supply.Error : EvalResult<IReadOnlyList<Result>?>.Ok(supply.Value);
    }

    /// <summary>
    /// The prepared loop binding of a USER-shaped step (<see cref="PrepareGenericLoopStep"/>); every other
    /// callable shape binds through its own ordinary dispatcher, so nothing is prepared for it.
    /// </summary>
    private static PreparedGenericLoopStep PrepareUserLoopStep(Algorithm step, EvalCtx ctx)
        => step is Algorithm.User ? PrepareGenericLoopStep(step, ctx) : default;

    /// <summary>
    /// The prepared loop binding of a planned loop's generic continuation after a handover: the
    /// ordinary preparation (<see cref="PrepareGenericLoopStep"/>) of the head the planner ADMITTED
    /// (<c>LoopPlanTemplate.AdmittedHead</c>), never of the step's caller-owned head as it is now.
    /// The view only derives the binding; the step itself is still what the iterations evaluate.
    /// Only a user step is ever planned.
    /// </summary>
    private static PreparedGenericLoopStep PrepareAdmittedLoopStep(
        Algorithm step, IReadOnlyList<ParameterPattern> admittedHead, EvalCtx ctx)
        => step is Algorithm.User user ? PrepareGenericLoopStep(user with { ParameterPatterns = admittedHead }, ctx) : default;

    /// <summary>
    /// The name of a loop step's own call frame (and of a family step's <c>NoMatchingBranch</c>): the written
    /// expression its SUPPLY CELL retains — the step argument as written or, for a cell transported through a
    /// parameter, the argument originally written for it (<see cref="SupplyCell"/>) — named as the ordinary call
    /// names its callee; a cell with no written source (a spread item) is the loop's step. Lean: <c>loopStepName</c>.
    /// </summary>
    private static CallDiagnosticName StepDiagnosticName(ResolvedArgumentAlgorithm step, string loopName)
        => (step.Cell is { } cell ? cell.Source : step.Source) is { } source
            ? CallDiagnosticName.FromExpression(source)
            : CallDiagnosticName.FromKnown(loopName + " step");

    // The callee context of a completed binding: the boundary's fresh need tier (MintNeedBindingContext —
    // the shadowed inherited tier with the callee's own cells before it), everything else the caller's.
    private static EvalCtx WithNeedBindings(EvalCtx ctx, NeedEnv bindings, IReadOnlyList<string> names)
        => ctx.WithNeedEnv(MintNeedBindingContext(bindings, ctx.NeedEnv, names));

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static EvalResult<CountedResult> EvalNeedUserBodyCounted(
        Algorithm callee, OutputBundle arguments, EvalCtx ctx, ValEnv values, CallDiagnosticName name)
    {
        var occurrences = MetaOccurrenceSlots(callee, arguments, ctx, out var sources);
        var supply = FormNeedSupply(arguments, ctx, values, asynchronous: false, sources, callee).GetAwaiter().GetResult();
        if (supply.IsError) return supply.Error;
        return EvalNeedUserSupplyCounted(callee, supply.Value, ctx, values, name, variadicArityStyle: true, occurrences);
    }

    /// <summary>
    /// META-DIAG-2: a call's WRITTEN slots, when, and only when, the binder can use them — the callee
    /// declares a META parameter (always top-level, <see cref="ParameterPattern.FindMetaViolation"/>), which
    /// only a run that retains invocation plans can bind (J7). A META capture refusal is then positioned at
    /// the argument as written at this call (<see cref="AnnotateMetaBindingRefusal"/>); every other call
    /// records nothing and allocates nothing. A spread-free call reuses its argument bundle; a call
    /// with spreads records the effective slots through <see cref="FormNeedSupply"/>'s sources list.
    /// </summary>
    private static IReadOnlyList<Expr?>? MetaOccurrenceSlots(
        Algorithm callee, OutputBundle arguments, EvalCtx ctx, out List<Expr?>? sources)
    {
        sources = null;
        if (!BindsMetaParameter(callee, ctx)) return null;
        if (HasExplicitSupplySpread(arguments)) return sources = new List<Expr?>(arguments.Count);
        return arguments;
    }

    private static bool HasExplicitSupplySpread(OutputBundle arguments)
    {
        for (var i = 0; i < arguments.Count; i++)
            if (arguments[i] is Expr.SequenceSpread) return true;
        return false;
    }

    private static bool BindsMetaParameter(Algorithm callee, EvalCtx ctx)
    {
        if (!ctx.Budget.RetainsInvocationPlans) return false;
        var patterns = callee.ParameterPatterns;
        for (var i = 0; i < patterns.Count; i++)
            if (patterns[i] is CaptureParameterPattern { Kind: ParameterKind.Meta })
                return true;
        return false;
    }

    private static EvalError NeedCallArityError(Algorithm callee, IReadOnlyList<NeedPattern> patterns, int supplied, CallDiagnosticName name, EvalCtx ctx, bool variadicStyle)
    {
        var renderedName = name.Render(ctx);
        var arity = NeedLevelArity(patterns);
        return variadicStyle && arity.HasCollectingCapture && patterns.All(pattern => pattern.Name is not null)
            ? new EvalError.VariadicArityMismatch(renderedName, arity.Minimum, supplied) { Signature = CallableSignature.FromAlgorithm(renderedName, callee) }
            : new EvalError.ArityMismatch(arity.Minimum, supplied) { Signature = CallableSignature.FromAlgorithm(renderedName, callee), InferredImplicitParameters = ImplicitParameterProvenance.CollectFromPatterns(callee.ParameterPatterns) };
    }

    // A call result crosses the call's value boundary (VAL-06: ONE value, counted by ValueCount),
    // for an ordinary call and a map/filter/reduce callback invocation alike (HO-03, Q-25 resolved
    // October 2026). `variadicArityStyle` only shapes the CARDINALITY diagnostic: an ordinary call
    // reports a collecting callee's arity failure as VariadicArityMismatch, while a callback
    // invocation keeps the plain ArityMismatch shape named by its role. It never changes a result.
    // `valueBoundary: false` returns the SAME execution's output before that boundary — the
    // property-level counted result a qualifying zero-supply invocation publishes (CACHE-PUB-1;
    // Lean `evalNeedUserSupplyOutput`), which its caller then re-counts.
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static EvalResult<CountedResult> EvalNeedUserSupplyCounted(
        Algorithm callee, IReadOnlyList<NeedCell> supply, EvalCtx ctx, ValEnv values, CallDiagnosticName name, bool variadicArityStyle,
        IReadOnlyList<Expr?>? occurrences = null, bool valueBoundary = true)
    {
        // A flat plain capture head with a matching supply count binds straight from the stored
        // patterns (BindFlatCaptureHead). Every other head, and every other supply count, is translated:
        // a wide head from the run's validated preparation (NeedCallPatterns).
        var env = BindFlatCaptureHead(callee.ParameterPatterns, supply);
        if (env is null)
        {
            // The call's ONE top-level cardinality decision, reported in the call's own shape.
            var patterns = NeedCallPatterns(callee.ParameterPatterns, ctx.Budget);
            if (!NeedAcceptsCardinality(patterns, supply.Count)) return NeedCallArityError(callee, patterns, supply.Count, name, ctx, variadicArityStyle);
            var bindings = BindAcceptedNeedPatterns(patterns, supply, ctx, asynchronous: false, family: false, occurrences).GetAwaiter().GetResult();
            // An argument the binder inspects is a SUBORDINATE computation of the call (Q-36).
            if (bindings.IsError) return NestMissingOutput(bindings.Error);
            env = bindings.Value!;
        }
        if (callee.Output.Count == 0) return new EvalError.MissingOutput();
        // ONE projection of the names per call: it shadows the inherited tiers and enters the body.
        var names = callee.Params;
        // A value view's zero-supply invocation reads its binding cell (L-RUN, M4★): never a rerun of the row.
        var output = ValueViewCell(callee, ctx) is { } viewCell
            ? RetainedCellValue(viewCell, ctx)
            : EvalBoundUserBodyCounted(callee, WithNeedBindings(ctx, env, names), ShadowValEnv(values, names), names, invoked: true);
        return valueBoundary ? ReCountValueBoundary(output) : output;
    }

    /// <summary>
    /// The body of a callee whose parameters a binding boundary has bound:
    /// <see cref="EvalAlgOutputCountedCore"/> over the bound context, entered with the parameter names
    /// that boundary ALREADY projected to shadow the inherited tiers. <c>Params</c> is a fresh
    /// projection on every read, so reading it again at body entry cost one more array per call
    /// (2026-11 allocation attribution); nothing is stored, and each call still projects its own.
    /// <para>For a user algorithm without a deferred region the shared core is exactly these steps:
    /// the body admission (<see cref="OutputRowsAccessError"/>, which the core asks too), one entered
    /// context, the rows. <paramref name="names"/> must be the callee's <c>Params</c> read at this
    /// call, which is what the core's own entry reads. A deferred body, which materializes first,
    /// and every other callee keep the shared core. Lean: <c>evalAlgOutputCounted</c>.</para>
    /// </summary>
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static EvalResult<CountedResult> EvalBoundUserBodyCounted(
        Algorithm callee, EvalCtx ctx, ValEnv values, IReadOnlyList<string> names, bool invoked)
    {
        if (callee is not Algorithm.User { DeferredRegion: null })
            return EvalAlgOutputCountedCore(callee, ctx, values, invoked);
        if (OutputRowsAccessError(callee, ctx) is { } accessError)
            return accessError;
        var prepared = EvalOutputRowsPrepared(callee.Output, EnterAlgorithmBody(callee, ctx, values, names, invoked: invoked), ctx, values);
        return prepared.IsError
            ? prepared.Error
            : EvalResult<CountedResult>.Ok(prepared.Value.Counted);
    }

    /// <summary>MIRROR OF <see cref="EvalBoundUserBodyCounted"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedResult>> EvalBoundUserBodyCountedAsync(
        Algorithm callee, EvalCtx ctx, ValEnv values, IReadOnlyList<string> names, bool invoked)
    {
        if (callee is not Algorithm.User { DeferredRegion: null })
            return await EvalAlgOutputCountedCoreAsync(callee, ctx, values, invoked).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (OutputRowsAccessError(callee, ctx) is { } accessError)
            return accessError;
        var prepared = await EvalOutputRowsPreparedAsync(callee.Output, EnterAlgorithmBody(callee, ctx, values, names, invoked: invoked), ctx, values).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        return prepared.IsError
            ? prepared.Error
            : EvalResult<CountedResult>.Ok(prepared.Value.Counted);
    }

    /// <summary>MIRROR OF <see cref="EvalNeedUserBodyCounted"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedResult>> EvalNeedUserBody(
        Algorithm callee, OutputBundle arguments, EvalCtx ctx, ValEnv values, CallDiagnosticName name)
    {
        var occurrences = MetaOccurrenceSlots(callee, arguments, ctx, out var sources);
        var supply = await FormNeedSupply(arguments, ctx, values, asynchronous: true, sources, callee).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (supply.IsError) return supply.Error;
        return await EvalNeedUserSupply(callee, supply.Value, ctx, values, name, variadicArityStyle: true, occurrences).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
    }

    private static async ValueTask<EvalResult<CountedResult>> EvalNeedUserSupply(
        Algorithm callee, IReadOnlyList<NeedCell> supply, EvalCtx ctx, ValEnv values, CallDiagnosticName name, bool variadicArityStyle,
        IReadOnlyList<Expr?>? occurrences = null, bool valueBoundary = true)
    {
        // MIRROR OF EvalNeedUserSupplyCounted — keep in lock-step, the flat direct path included.
        var env = BindFlatCaptureHead(callee.ParameterPatterns, supply);
        if (env is null)
        {
            var patterns = NeedCallPatterns(callee.ParameterPatterns, ctx.Budget);
            if (!NeedAcceptsCardinality(patterns, supply.Count)) return NeedCallArityError(callee, patterns, supply.Count, name, ctx, variadicArityStyle);
            var bindings = await BindAcceptedNeedPatterns(patterns, supply, ctx, asynchronous: true, family: false, occurrences).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
            // An argument the binder inspects is a SUBORDINATE computation of the call (Q-36).
            if (bindings.IsError) return NestMissingOutput(bindings.Error);
            env = bindings.Value!;
        }
        if (callee.Output.Count == 0) return new EvalError.MissingOutput();
        var names = callee.Params;
        var output = ValueViewCell(callee, ctx) is { } viewCell
            ? await RetainedCellValueAsync(viewCell, ctx).ConfigureAwait(FoldTrampoline.CaptureFoldContext)
            : await EvalBoundUserBodyCountedAsync(callee, WithNeedBindings(ctx, env, names), ShadowValEnv(values, names), names, invoked: true).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        return valueBoundary ? ReCountValueBoundary(output) : output;
    }

    /// <summary>
    /// One callback invocation of a higher-order builtin (the map transform, the filter predicate,
    /// the reduce step) over already-evaluated values, each ONE Ready cell bound by the callee's own
    /// ordinary machinery (HO-02). The invocation IS the ordinary call (HO-03, Q-25 resolved October
    /// 2026): a user algorithm and a clause family alike (PAT-11: a family is an ordinary callable)
    /// return their ordinary call result — the ONE value the call boundary delivers, several rows
    /// arriving as one sequence value — and a builtin's one result is already a value. The receiving
    /// builtin uses that value whole: map stores it as one element, reduce passes it as the next
    /// accumulator, filter reads its Boolean. A callback's arity failure keeps the plain
    /// <c>ArityMismatch</c> shape (<c>variadicArityStyle: false</c>), its only difference from an
    /// ordinary call. The synchronous route runs the ordinary call's own synchronous drivers
    /// (<see cref="EvalNeedFamilySupplyCounted"/>, <see cref="EvalNeedUserSupplyCounted"/>), the
    /// asynchronous route their twins: one implementation of each driver per family. Lean:
    /// <c>evalUserCallbackCallCounted</c> / <c>evalConditionalCallbackCallCounted</c>.
    /// </summary>
    private static ValueTask<EvalResult<CountedResult>> EvalNeedCallbackBody(
        Algorithm callee, IReadOnlyList<CountedResult> arguments, EvalCtx ctx, ValEnv values,
        string name, bool asynchronous)
        // Direct array fills, in argument order: no LINQ iterator or delegate per invocation.
        => EvalNeedCallbackSupply(callee, ReadyCells(arguments), ctx, values, name, asynchronous);

    /// <summary>
    /// One callback invocation over an ALREADY FORMED supply: the dispatch of
    /// <see cref="EvalNeedCallbackBody"/>, whose cells are all Ready, and of a <c>reduce</c> step,
    /// whose accumulator cell is DEFERRED (lazy <c>reduce</c> accumulators, November 2026:
    /// <see cref="ReduceFold"/>). The callee binds the cells through its own ordinary machinery —
    /// a user algorithm's binder, a clause family's dispatch, a builtin's argument roles — so a
    /// cell is demanded exactly where the ordinary call would demand that argument, and never
    /// here. Lean: the dispatch of a formed supply, <c>evalSuppliedCallCounted</c>.
    /// <para>The synchronous route runs the plain <see cref="EvalNeedCallbackSupplyCounted"/>, the asynchronous
    /// route its twin: a <c>reduce</c> step suspended while its accumulator is evaluated keeps this frame on the
    /// host stack, where an async method run to completion would add its state machine.</para>
    /// </summary>
    private static ValueTask<EvalResult<CountedResult>> EvalNeedCallbackSupply(
        Algorithm callee, IReadOnlyList<NeedCell> supply, EvalCtx ctx, ValEnv values,
        string name, bool asynchronous)
    {
        // The synchronous callback has its own method-builder boundary. A heap callback inherits its
        // caller's ambient state and keeps changes local to that invocation, including when it suspends.
        using var hostScope = new FoldTrampoline.CallbackHostScope();
        return asynchronous
            ? EvalNeedCallbackSupplyAsync(callee, supply, ctx, values, name)
            : EvalNeedCallbackSupplyInContext(callee, supply, ctx, values, name);
    }

    // The async method builder restores the caller's execution and synchronization contexts when a
    // synchronous callback returns or throws, including under suppressed flow. The asynchronous driver
    // already has its own builder. A general fold uses the accumulator demand's boundary instead.
#pragma warning disable CS1998 // Use the builder's context boundary while completing on this thread.
    private static async ValueTask<EvalResult<CountedResult>> EvalNeedCallbackSupplyInContext(
        Algorithm callee, IReadOnlyList<NeedCell> supply, EvalCtx ctx, ValEnv values, string name)
        => EvalNeedCallbackSupplyCounted(callee, supply, ctx, values, name);
#pragma warning restore CS1998

    // The synchronous dispatch of a formed callback supply (EvalNeedCallbackSupply).
    private static EvalResult<CountedResult> EvalNeedCallbackSupplyCounted(
        Algorithm callee, IReadOnlyList<NeedCell> supply, EvalCtx ctx, ValEnv values, string name)
    {
        if (callee is Algorithm.Builtin builtin)
        {
            var resolved = ResolvedSupply(supply);
            return NestMissingOutput(ApplyBuiltinCountedResolved(builtin.Id, resolved, ctx, values));
        }
        if (callee is Algorithm.Conditional)
            return EvalNeedFamilySupplyCounted(callee, supply, ctx, values, CallDiagnosticName.FromKnown(name));
        return EvalNeedUserSupplyCounted(callee, supply, ctx, values, CallDiagnosticName.FromKnown(name), variadicArityStyle: false);
    }

    /// <summary>
    /// MIRROR OF <see cref="EvalNeedCallbackSupplyCounted"/> — keep in lock-step. Not an async method
    /// (C# implementation only, November 2026): a user algorithm's or a clause family's invocation is
    /// returned as the driver's own pending computation, so a <c>reduce</c> step suspended while its
    /// accumulator is evaluated holds no frame of this dispatch. Only a builtin callee's result is
    /// finished after it completes (<see cref="NestMissingOutputAsync"/>).
    /// </summary>
    private static ValueTask<EvalResult<CountedResult>> EvalNeedCallbackSupplyAsync(
        Algorithm callee, IReadOnlyList<NeedCell> supply, EvalCtx ctx, ValEnv values, string name)
    {
        if (callee is Algorithm.Builtin builtin)
        {
            var resolved = ResolvedSupply(supply);
            return NestMissingOutputAsync(ApplyBuiltinCountedResolvedAsync(builtin.Id, resolved, ctx, values));
        }
        if (callee is Algorithm.Conditional)
            return EvalNeedFamilySupply(callee, supply, ctx, values, CallDiagnosticName.FromKnown(name));
        return EvalNeedUserSupply(callee, supply, ctx, values, CallDiagnosticName.FromKnown(name), variadicArityStyle: false);
    }

    // NestMissingOutput applied once `pending` completes: the result-finishing step of a dispatch that
    // returns a pending computation instead of awaiting it in a frame of its own.
    private static async ValueTask<EvalResult<CountedResult>> NestMissingOutputAsync(ValueTask<EvalResult<CountedResult>> pending)
        => NestMissingOutput(await pending.ConfigureAwait(FoldTrampoline.CaptureFoldContext));

    // One Ready cell per already-evaluated value, in order (a callback's supply).
    private static NeedCell[] ReadyCells(IReadOnlyList<CountedResult> values)
    {
        var cells = new NeedCell[values.Count];
        for (var i = 0; i < cells.Length; i++)
            cells[i] = NeedCell.Ready(values[i]);
        return cells;
    }

    /// <summary>MIRROR OF <see cref="EvalNeedFamilyBodyCounted"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedResult>> EvalNeedFamilyBody(
        Algorithm callee, OutputBundle arguments, EvalCtx ctx, ValEnv values, CallDiagnosticName name)
    {
        var supply = await FormNeedSupply(arguments, ctx, values, asynchronous: true, boundCallee: callee).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (supply.IsError) return supply.Error;
        return await EvalNeedFamilySupply(callee, supply.Value, ctx, values, name).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
    }

    private readonly record struct NeedFamilyActivation(Algorithm Body, EvalCtx Context, ValEnv Values);

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static EvalResult<CountedResult> EvalNeedFamilyBodyCounted(
        Algorithm callee, OutputBundle arguments, EvalCtx ctx, ValEnv values, CallDiagnosticName name)
    {
        var supply = FormNeedSupply(arguments, ctx, values, asynchronous: false, boundCallee: callee).GetAwaiter().GetResult();
        if (supply.IsError) return supply.Error;
        return EvalNeedFamilySupplyCounted(callee, supply.Value, ctx, values, name);
    }

    // The family twins of the user drivers above: ONE dispatch (BindNeedFamilySupply*), then the
    // selected body's counted output at the call's value boundary — for an ordinary call and a
    // callback invocation alike (HO-03, PAT-11). The selected body is read by the shared core
    // EvalAlgOutputCountedCore, as the twin reads EvalAlgOutputCountedCoreAsync.
    // Lean: evalNeedFamilySupply.
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static EvalResult<CountedResult> EvalNeedFamilySupplyCounted(
        Algorithm callee, IReadOnlyList<NeedCell> supply, EvalCtx ctx, ValEnv values, CallDiagnosticName name)
    {
        var matched = BindNeedFamilySupplyCounted(callee, supply, ctx, values, name);
        if (matched.IsError) return matched.Error;
        return ReCountValueBoundary(EvalAlgOutputCountedCore(matched.Value.Body, matched.Value.Context, matched.Value.Values));
    }

    /// <summary>MIRROR OF <see cref="EvalNeedFamilySupplyCounted"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedResult>> EvalNeedFamilySupply(
        Algorithm callee, IReadOnlyList<NeedCell> supply, EvalCtx ctx, ValEnv values, CallDiagnosticName name)
    {
        var matched = await BindNeedFamilySupply(callee, supply, ctx, values, name).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (matched.IsError) return matched.Error;
        return ReCountValueBoundary(await EvalAlgOutputCountedCoreAsync(matched.Value.Body, matched.Value.Context, matched.Value.Values).ConfigureAwait(FoldTrampoline.CaptureFoldContext));
    }

    // The FAMILY-level decision before any clause (Lean: selectNeedFamilyBranch). First come the
    // duplicate heads. Then, if no clause's head accepts the supply count, the call is an
    // ArityMismatch with the first clause's minimum (0 when there is no clause). Which clause binds
    // is each clause's own gate afterwards, in written order: the driver's per-clause check, where a
    // refused count is that clause's non-match, then BindAcceptedNeedPatterns in family mode (a flat
    // literal head binds through its equivalent direct path, BindFlatLiteralHead, and a run of
    // literal-only heads through its index, LiteralClauseRun, which replays the run's ordered attempts
    // only where they demand or select).
    // The verdict, the translated heads and the runs' indexes are a pure function of the branch list,
    // decided ONCE per run per list (NeedFamilyPreparationCache); every call still checks the verdict
    // first and then decides its own arity. The driver selects bodies from the same prepared view.
    private static EvalResult<NeedFamilyPreparation> PrepareNeedFamilyHeads(
        Algorithm callee, int supplied, in EvalCtx ctx)
    {
        NeedFamilyPreparation family;
        try
        {
            family = NeedFamilyPreparationOf(callee, ctx);
        }
        catch (OperationCanceledException error) when (ctx.Budget.CarriesCancellation(error))
        {
            return ctx.Budget.RetainHostTermination(error);
        }
        if (family.Heads is not { } heads) return new EvalError.DuplicateBranchPattern();
        for (var i = 0; i < heads.Length; i++)
            if (NeedAcceptsCardinality(heads[i], supplied)) return EvalResult<NeedFamilyPreparation>.Ok(family);
        return new EvalError.ArityMismatch(heads.Length == 0 ? 0 : NeedMinimumSuppliedSlots(heads[0]), supplied);
    }

    // The clause-attempt observation both family drivers share (SEC-02-FU2, ClauseAttemptObservations):
    // an attempt is recorded just before the clause's binder, which may demand its supplied values,
    // and its outcome from the binder's own result. Passive — a null observer records nothing, and
    // no call demands, checkpoints, or decides anything. The opt-in collector owns dispatch/attempt
    // bookkeeping: no observation locals or extra frames survive across a recursive binder demand.
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.AggressiveInlining)]
    private static void ObserveFamilyStart(Algorithm callee, in EvalCtx ctx)
        => ctx.Observations?.ClauseAttempts?.BeginDispatch(callee);

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.AggressiveInlining)]
    private static void ObserveClauseAttempt(int clause, in EvalCtx ctx)
        => ctx.Observations?.ClauseAttempts?.RecordAttempt(clause);

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.AggressiveInlining)]
    private static void ObserveClauseOutcome(in EvalResult<NeedEnv?> bindings, in EvalCtx ctx)
    {
        if (ctx.Observations?.ClauseAttempts is not { } observer) return;
        // A run its host ended leaves the attempt pending, whether the exception was thrown past
        // this frame or arrives as the run's marker (an asynchronous twin run carries it by value).
        if (bindings.IsError && bindings.Error.IsHostTermination) return;
        observer.RecordOutcome(bindings.IsError ? ClauseAttemptOutcome.Error
            : bindings.Value is null ? ClauseAttemptOutcome.NonMatch : ClauseAttemptOutcome.Matched);
    }

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.AggressiveInlining)]
    private static void ObserveFamilyUnmatched(in EvalCtx ctx)
        => ctx.Observations?.ClauseAttempts?.EndUnmatchedDispatch();

    private static NeedFamilyActivation ActivateNeedFamilyBranch(
        Algorithm callee, Algorithm selected, NeedEnv matched, EvalCtx ctx, ValEnv values)
    {
        var names = new string[matched.Count];
        for (var i = 0; i < names.Length; i++) names[i] = matched[i].Name;
        var boundCtx = WithNeedBindings(ctx.Push(callee), matched, names);
        var boundValues = ShadowValEnv(values, names);
        return new(ChildOfConditionalCall(callee, selected, names, boundCtx, boundValues), boundCtx, boundValues);
    }

    // The synchronous driver avoids retaining an async continuation frame while a literal
    // pattern demands a recursive argument. Both drivers use the same supply, binder and
    // activation operations; only deferred branch materialization may actually suspend.
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static EvalResult<NeedFamilyActivation> BindNeedFamilySupplyCounted(
        Algorithm callee, IReadOnlyList<NeedCell> supply, EvalCtx ctx, ValEnv values, CallDiagnosticName name)
    {
        var prepared = PrepareNeedFamilyHeads(callee, supply.Count, ctx);
        if (prepared.IsError) return prepared.Error;
        var family = prepared.Value;
        ObserveFamilyStart(callee, ctx);
        for (var i = 0; i < family.BranchCount(); i++)
        {
            // The clause's ONE cardinality gate, in family mode: a refused count is its non-match.
            // Decided here rather than in a gated binder frame, so a literal or structural pattern
            // that demands a recursive argument holds no extra frame (stack headroom per level).
            var head = family.HeadAt(i);
            if (!NeedAcceptsCardinality(head, supply.Count)) continue;
            var run = family.LiteralRunAt(i, supply);
            EvalResult<NeedEnv?> bindings;
            if (run is not null)
            {
                // A literal clause run starts here: its index replays only the attempts that demand or select
                // (LiteralClauseRun). The dispatch resumes at the selected clause, or past the run.
                bindings = LiteralRunBindings(SelectLiteralRunClause(run, supply, ctx.Observations), run, ref i);
            }
            else
            {
                ObserveClauseAttempt(i, ctx);
                // A flat literal head binds directly (no dictionaries, stacks or binder state machine).
                bindings = IsFlatLiteralHead(head, supply)
                    ? BindFlatLiteralHead(head, supply, in ctx)
                    : BindAcceptedNeedPatterns(head, supply, ctx, asynchronous: false, family: true).GetAwaiter().GetResult();
                ObserveClauseOutcome(bindings, ctx);
            }
            // An argument a clause pattern inspects is a SUBORDINATE computation of the call (Q-36).
            if (bindings.IsError) return NestMissingOutput(bindings.Error);
            if (bindings.Value is not { } matched) continue;
            var selected = SelectedBranchBody(family.BranchAt(i), ctx);
            if (selected.IsError) return selected.Error;
            return EvalResult<NeedFamilyActivation>.Ok(ActivateNeedFamilyBranch(callee, selected.Value, matched, ctx, values));
        }
        ObserveFamilyUnmatched(ctx);
        return new EvalError.NoMatchingBranch(name.Render(ctx));
    }

    /// <summary>MIRROR OF <see cref="BindNeedFamilySupplyCounted"/>, the synchronous family driver; shared operations own every binding rule.</summary>
    private static async ValueTask<EvalResult<NeedFamilyActivation>> BindNeedFamilySupply(
        Algorithm callee, IReadOnlyList<NeedCell> supply, EvalCtx ctx, ValEnv values, CallDiagnosticName name)
    {
        var prepared = PrepareNeedFamilyHeads(callee, supply.Count, ctx);
        if (prepared.IsError) return prepared.Error;
        var family = prepared.Value;
        ObserveFamilyStart(callee, ctx);
        for (var i = 0; i < family.BranchCount(); i++)
        {
            var head = family.HeadAt(i);
            if (!NeedAcceptsCardinality(head, supply.Count)) continue;
            var run = family.LiteralRunAt(i, supply);
            EvalResult<NeedEnv?> bindings;
            if (run is not null)
            {
                // A literal clause run starts here: its index replays only the attempts that demand or select
                // (LiteralClauseRun). The dispatch resumes at the selected clause, or past the run.
                bindings = LiteralRunBindings(await SelectLiteralRunClauseAsync(run, supply, ctx.Observations).ConfigureAwait(FoldTrampoline.CaptureFoldContext), run, ref i);
            }
            else
            {
                ObserveClauseAttempt(i, ctx);
                // As in the synchronous driver: a flat literal head binds directly. Separate await sites
                // keep this state machine's frame closest to its former size.
                if (!IsFlatLiteralHead(head, supply))
                    bindings = await BindAcceptedNeedPatterns(head, supply, ctx, asynchronous: true, family: true).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
                else
                    bindings = await BindFlatLiteralHeadAsync(head, supply, ctx).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
                ObserveClauseOutcome(bindings, ctx);
            }
            // An argument a clause pattern inspects is a SUBORDINATE computation of the call (Q-36).
            if (bindings.IsError) return NestMissingOutput(bindings.Error);
            if (bindings.Value is not { } matched) continue;
            var selected = await SelectedBranchBodyAsync(family.BranchAt(i), ctx).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
            if (selected.IsError) return selected.Error;
            return EvalResult<NeedFamilyActivation>.Ok(ActivateNeedFamilyBranch(callee, selected.Value, matched, ctx, values));
        }
        ObserveFamilyUnmatched(ctx);
        return new EvalError.NoMatchingBranch(name.Render(ctx));
    }

    private static NeedCell ExistingArgumentCell(ResolvedArgumentAlgorithm argument, EvalCtx ctx, ValEnv values)
        => argument.Cell ?? new NeedCell(() => EvalResolvedArgumentCounted(argument, ctx, values),
            () => EvalResolvedArgumentCountedAsync(argument, ctx, values),
            () => EvalResult<Algorithm?>.Ok(argument.Algorithm),
            argument.Source?.Span, source: argument.Source, budget: ctx.Budget, token: ctx.Budget.CancellationToken);

    /// <summary>
    /// THE NATIVE LOOP ENTRY of <c>while</c>/<c>repeat</c> over its logical components (META-S3-3): the
    /// step argument (the captured plan's canonical callee cell), the remaining iteration count of a
    /// <c>repeat</c> (already demanded and validated, RP-1; ignored by <c>while</c>), and the initial
    /// state cells (the captured plan's ONE sticky supply, possibly empty, OD-1) with the slots written for
    /// them in the captured call (<paramref name="initialSources"/>, parallel to the cells, or <c>null</c>).
    /// It owns what happens ONCE per loop, and only when a round will run: the loop passes the host-stack
    /// backstop of its entry first (<see cref="EvaluationBudget.TryAdmitLoopEntry"/>: a loop-step invocation
    /// charges no depth, so this is the one probe that recursion routed through loop steps crosses at every
    /// level on every strategy; the async run first continues on a fresh stack, <see cref="StackHop"/>), it is
    /// admitted as ONE loop running at once and stays counted until this entry returns
    /// (<see cref="EnterActiveLoop"/>, the loop-nesting limit, Q-39), the step's CALLABLE is projected
    /// only when an iteration needs it, the optimizer (<see cref="LoopOptimizer"/>) is tried once the step
    /// is projected, and the step's binding is prepared once. Every generic round then runs in the ONE round
    /// kernel (<see cref="RunGenericLoopRounds"/>) — this route's rounds and, after a planned handover, the
    /// generic continuation's: <c>while</c> rounds read their flag condition first (LOOP-CF1), and the final
    /// state is materialized at the one result site
    /// (<see cref="MakeCheckedLoopStateResult"/>). ROUND 1 KEEPS THE WRITTEN SLOTS: the first round runs over
    /// the captured call's own cells and passes their slots to the step invocation, so a builtin step's
    /// failure there is the direct call's; every later round runs over Ready cells, which have none. The
    /// slots are diagnostic identity only — no value, effect, demand order, step or depth charge reads them.
    /// Lean: the loop arms of <c>applyBuiltinCounted</c> after <c>metaLoopCaptureSourced</c>.
    /// </summary>
    private static async ValueTask<EvalResult<CountedResult>> EvalNeedLoop(
        BuiltinId builtin, ResolvedArgumentAlgorithm stepArgument, long remaining,
        IReadOnlyList<NeedCell> state, EvalCtx ctx, ValEnv values, IReadOnlyList<Expr?>? initialSources, bool asynchronous)
    {
        FoldTrampoline.ForkHostScope();
        var repeat = builtin == BuiltinId.@repeat;
        ctx.LoopDiagnostics?.RecordLoopExecution();

        Algorithm? step = null;
        PreparedGenericLoopStep prepared = default;
        // The step's written spelling names its own call frame (LOOP-08): a family's or builtin's
        // ordinary failure is reported under it, exactly as the ordinary call reports it.
        var stepName = StepDiagnosticName(stepArgument, repeat ? "repeat" : "while");
        // The loop's setup runs exactly when a round will. Otherwise nothing is projected, planned or
        // prepared, and the kernel, running no round, never reads the null step.
        if (!repeat || remaining > 0)
        {
            // THE LOOP-ENTRY HOST-STACK BACKSTOP, before the step is projected, planned or invoked. A
            // loop-step invocation enters no depth level, so recursion routed through loop steps passes
            // no invocation chokepoint or row-loop funnel; this entry is the one boundary every level of
            // it crosses, on every strategy (EvaluationBudget.TryAdmitLoopEntry: no step, no depth, and
            // nothing observed while the host stack has headroom). A loop of zero rounds nests nothing
            // and is not probed.
            // TWIN-ONLY (the synchronous run never hops): see StackHop.
            if (asynchronous && StackHop.HostStackIsLow()) await new StackHop();
            if (ctx.Budget.TryAdmitLoopEntry() is { } stackRefusal) return stackRefusal;
            // THE LOOP-NESTING LIMIT (Q-39; EvaluationBudget.TryEnterLoop), after the hop and the
            // backstop and before the step is projected, planned or invoked: this loop now counts as
            // ONE loop running at once, until the `using` ends with this block — through every
            // round, the final state's demand, a suspension, and a planned loop's handover to the
            // generic rounds. A refused loop was never admitted: it charges and runs nothing, and
            // its empty scope ends nothing.
            using var activeLoop = EnterActiveLoop(ctx, out var nestingRefusal);
            if (nestingRefusal is not null) return nestingRefusal;
            // CALLABLE projection only now, when an iteration needs the step: a zero-iteration
            // `repeat` never projects or validates it (LOOP-05), and a step argument with no
            // CALLABLE identity is NotAnAlgorithm (Q-06, LOOP-08), never a VALUE demand.
            // META-S3-0b: the async loop consumes the awaited projection outcome through the
            // async resolution adapter (same slot, same point, same diagnostics).
            var projection = asynchronous
                ? await ProjectLoopStepAsync(stepArgument, builtin, ctx).ConfigureAwait(FoldTrampoline.CaptureFoldContext)
                : ProjectLoopStep(stepArgument, builtin);
            if (projection.IsError) return projection.Error;
            step = projection.Value;
            // A step projected as a STRUCTURE (M4★: a supplied or captured carrier) invokes its
            // INVOCATION target: the forwarding hop adds no step, depth or activation, so the loop
            // runs — and the optimizer plans — the target itself, normalized once here.
            if (step is Algorithm.Alias aliasStep)
            {
                var target = asynchronous
                    ? await ResolveAliasTargetAsync(aliasStep, ctx).ConfigureAwait(FoldTrampoline.CaptureFoldContext)
                    : ResolveAliasTarget(aliasStep, ctx);
                if (target.IsError) return target.Error;
                step = target.Value;
            }
            var eligible = IsOptimizedLoopShapeEligible(step, out var shapeFallback);
            if (!asynchronous && ctx.EnableLoopOptimization && eligible)
            {
                // A handover continues in the SAME round kernel as the generic route, over the handed-over
                // state as Ready cells (no written slot) and the binding of the head the planner ADMITTED
                // (PrepareAdmittedLoopStep), never a fresh read of the step's caller-owned head: the
                // continued rounds bind exactly as the planned ones did. That binding is prepared once per
                // handover, and never for a continuation of zero rounds.
                EvalResult<CountedResult> optimized;
                var taken = repeat
                    ? LoopOptimizer.TryEvaluateRepeat(step, remaining, state, ctx, values,
                        (admittedHead, count, slots) => RunGenericLoopRounds(step, count > 0 ? PrepareAdmittedLoopStep(step, admittedHead, ctx) : default,
                            repeat: true, count, ReadyStateCells(slots), stateSources: null, ctx, values, stepName, asynchronous: false).GetAwaiter().GetResult(), out optimized)
                    : LoopOptimizer.TryEvaluateWhile(step, state, ctx, values,
                        (admittedHead, slots) => RunGenericLoopRounds(step, PrepareAdmittedLoopStep(step, admittedHead, ctx),
                            repeat: false, remaining: long.MaxValue, ReadyStateCells(slots), stateSources: null, ctx, values, stepName, asynchronous: false).GetAwaiter().GetResult(), out optimized);
                if (taken)
                {
                    // The shape gate lets every non-user step through, but the planner takes USER steps
                    // only (LoopOptimizer.TryBuildLoopPlanTemplate refuses any other shape). A planned
                    // loop therefore never runs a builtin's first round, the one round that reads the
                    // written slots; its generic continuation runs over Ready cells, which have none.
                    System.Diagnostics.Debug.Assert(step is Algorithm.User,
                        "The loop planner took a non-user step; a builtin step's first round must keep the captured call's written slots.");
                    return optimized;
                }
                // The planner refused the step and already recorded that ONE fallback under
                // its own reason (OPT-FB-1); it is not recorded again here.
            }
            else
            {
                // No plan was attempted: this loop entry owns the fallback.
                ctx.LoopDiagnostics?.RecordOptimizedLoopFallback(asynchronous || !ctx.EnableLoopOptimization ? "loop optimization disabled" : shapeFallback ?? "loop plan unsupported step shape");
            }
            prepared = PrepareUserLoopStep(step, ctx);
            // The rounds and the final state's demand run INSIDE this block, while the loop is counted.
            return await RunGenericLoopRounds(step, prepared, repeat, remaining, state, initialSources, ctx, values, stepName, asynchronous).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        }
        // A loop of zero rounds: it was not admitted, and the kernel only materializes the incoming state.
        return await RunGenericLoopRounds(step, prepared, repeat, remaining, state, initialSources, ctx, values, stepName, asynchronous).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
    }

    /// <summary>
    /// THE ONE GENERIC ROUND KERNEL of <c>while</c>/<c>repeat</c>: every round the generic strategy runs is
    /// a round of this loop — the generic route's (<see cref="EvalNeedLoop"/>) and, after a planned loop
    /// hands over, the generic continuation's — so the two cannot drift, and a planned run's step count stays
    /// the generic one (Q-09b). A round charges ONE step first, before anything of it is evaluated (the
    /// charge also observes host cancellation), and then makes the ONE step invocation over the current
    /// state cells (<see cref="InvokeLoopStepSupply"/>). A <c>while</c> round reads its flag condition first
    /// (LOOP-06): a <c>false</c> verdict ends the loop with the state that entered the round. A
    /// <c>repeat</c> runs <paramref name="remaining"/> rounds (<c>while</c> ignores the count). An accepted
    /// round's next state is Ready cells, which have no written slot, so <paramref name="stateSources"/> —
    /// the slots written for the INITIAL cells, or <c>null</c> — reaches the first round only. The final
    /// state is materialized at the one result site (<see cref="MakeCheckedLoopStateResult"/>).
    /// <para>The caller owns what happens once per loop — projecting the step, attempting the optimizer,
    /// the loop's diagnostics — and PREPARES the step's binding (<paramref name="prepared"/>): the step's
    /// own head on the generic route (<see cref="PrepareUserLoopStep"/>), the head the planner admitted
    /// after a handover (<see cref="PrepareAdmittedLoopStep"/>). Beyond that binding the callers differ only
    /// in the first round's cells: the captured call's own, or the handed-over state as Ready cells. A loop
    /// of zero rounds — a <c>repeat</c> with nothing remaining — projects and prepares nothing, so
    /// <paramref name="step"/> is <c>null</c> exactly then.</para>
    /// <para>The count is a LONG, like the validated count it comes from, and it counts down in place. An
    /// <c>int</c> counter silently wraps past <c>int.MaxValue</c>, so a repeat count above 2^31 - 1 (legal:
    /// the count is narrowed from Decimal128 to long) would spin forever instead of finishing. Pinned
    /// structurally by <c>EvaluatorLoopTests.RepeatLoopGenericCounter_IsLongAtBothMirrorSites</c>.</para>
    /// Lean: <c>EvalBody.whileLoop</c> and the <c>repeatLoop</c> of the <c>repeat</c> arm.
    /// </summary>
    private static async ValueTask<EvalResult<CountedResult>> RunGenericLoopRounds(
        Algorithm? step, PreparedGenericLoopStep prepared, bool repeat, long remaining,
        IReadOnlyList<NeedCell> state, IReadOnlyList<Expr?>? stateSources,
        EvalCtx ctx, ValEnv values, CallDiagnosticName stepName, bool asynchronous)
    {
        FoldTrampoline.ForkHostScope();
        var loopName = repeat ? "repeat" : "while";
        while (!repeat || remaining > 0)
        {
            if (ctx.Budget.TryChargeStep() is { } limit) return limit;
            // A `while` round reads its step condition first (LOOP-06): `null` is a false verdict,
            // and the state that entered the round is the loop's final state.
            var output = await InvokeLoopStepSupply(
                step ?? throw new InvalidOperationException("A loop round ran without its step: only a loop of zero rounds leaves the step unprojected."),
                prepared, state, stateSources, ctx, values, loopName, stepName, conditionFirst: !repeat, asynchronous).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
            if (output.IsError) return output.Error;
            if (output.Value is not { } next) break;
            state = ReadyStateCells(next);
            // The next state is Ready cells: no slot was written for them.
            stateSources = null;
            if (repeat) remaining--;
        }
        var materialized = new List<Result>(state.Count);
        foreach (var cell in state)
        {
            var value = await DemandCell(cell, asynchronous).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
            if (value.IsError) return value.Error;
            materialized.Add(value.Value.Value);
        }
        return MakeCheckedLoopStateResult(ctx, materialized);
    }

    /// <summary>
    /// A PRODUCED loop state as cells — an accepted round's next state, or the state a planned loop hands
    /// over: Ready data, which has no written slot and no callable identity.
    /// </summary>
    private static NeedCell[] ReadyStateCells(IReadOnlyList<Result> slots)
        => slots.Select(value => NeedCell.Ready(new(value, value.ValueCount()))).ToArray();
}
