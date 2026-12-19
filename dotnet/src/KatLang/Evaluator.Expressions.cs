using System.Collections;
using System.Numerics;
using System.Runtime.CompilerServices;
using KatLang.Evaluation;
using KatLang.Evaluation.Caching;
using KatLang.Optimizations.Loops;
using KatLang.Optimizations.Sequences;

namespace KatLang;

/// <summary>
/// Expression evaluation: the iterative expression-spine machine, the Eval/EvalCounted dispatch, and native/host/Math dispatch including Math.Random sampling (the "Iterative expression-spine evaluation" and "Main eval" sections).
/// Part of the <see cref="Evaluator"/> partial class; the central state, lookup and open resolution,
/// the built-in prelude, and the run entry points remain in <c>Evaluator.cs</c>.
/// </summary>
public static partial class Evaluator
{
    // ── Iterative expression-spine evaluation ───────────────────────────────

    /// <summary>
    /// The pure-expression composite node kinds whose evaluation is driven by the
    /// iterative spine machine (<see cref="EvalExpressionSpineCounted"/>) instead of
    /// CLR recursion: unary and binary operators, comparison chains, postfix selection
    /// (whose receiver and ordinary selector slots are machine children), and list literals.
    /// These are the shapes whose
    /// recursive evaluation frames were measured to exhaust a 1 MiB stack within the
    /// structural depth ceiling (binary/unary spines at ~330-340 nodes, index spines at
    /// ~270-285, list spines at ~290-300 in Debug), so within-ceiling safety REQUIRES that their
    /// nesting consume no proportional call stack. Algorithm-carrying kinds (blocks, calls, dot-calls) stay on their
    /// recursive paths and are bounded by the structural ceiling instead; spread chains
    /// already have their own iterative handling (<see cref="EvalSequenceSpreadCounted"/>).
    /// <para>It is also the ONE decision of whether a child expression is pushed as a machine
    /// frame (no dispatch head) or delegated through <see cref="Eval"/> (one dispatch head),
    /// which is why the planned loop evaluator reads it too: a planned expression charges the
    /// expression-work checkpoints of exactly the dispatch this predicate selects
    /// (<c>LoopOptimizer.EvalLoopExprPlan</c>).</para>
    /// </summary>
    internal static bool IsExpressionSpineNode(Expr expr)
        => expr is Expr.Unary or Expr.Binary or Expr.Comparison or Expr.Index or Expr.ListLiteral;

    /// <summary>
    /// A ListLiteral frame's element accumulator together with its SEC-01 transient bound
    /// (<see cref="TransientSupply"/>): once it overflows, the remaining elements are evaluated
    /// count-only and the list's own reservation refuses its full size. The bound lives here, not
    /// in <see cref="ExpressionSpineFrame"/>, so the frame — allocated in one array per spine run
    /// (<see cref="ExpressionSpineInitialFrameCapacity"/> frames, doubled on demand) — does not grow.
    /// </summary>
    private sealed class ListSlotAccumulator : List<Result>
    {
        public TransientSupply Supply;
    }

    /// <summary>
    /// A ListLiteral frame's element accumulator. Only a literal with an explicit spread element can
    /// ever expand its supply, so only such a literal carries the bound (<see cref="ListSlotAccumulator"/>);
    /// any other literal's supply is purely written — never expanded, never overflowed, its total
    /// always its count — and accumulates in a plain list, without the bound's per-literal storage
    /// (SEC-01-FU allocation follow-up). The two accumulators admit, retain and refuse identically.
    /// </summary>
    private static List<Result> NewListSlots(IReadOnlyList<Expr> elements)
    {
        for (var i = 0; i < elements.Count; i++)
        {
            if (elements[i] is Expr.SequenceSpread)
                return new ListSlotAccumulator();
        }

        return [];
    }

    /// <summary>One written element's value into a ListLiteral accumulator (<see cref="NewListSlots"/>).</summary>
    private static void AddListSlot(List<Result> slots, Result slot, EvaluationBudget budget)
    {
        if (slots is ListSlotAccumulator bounded)
            AddSlotBounded(bounded, slot, budget, ref bounded.Supply);
        else
            slots.Add(slot);
    }

    /// <summary>One element's slots into a ListLiteral accumulator (<see cref="NewListSlots"/>).</summary>
    private static void AddListSlots(List<Result> slots, IReadOnlyList<Result> values, EvaluationBudget budget, bool expansion)
    {
        if (slots is ListSlotAccumulator bounded)
            AddSlotsBounded(bounded, values, budget, ref bounded.Supply, expansion);
        else
            slots.AddRange(values);
    }

    /// <summary>The ListLiteral supply's full size: an overflowed accumulator's counted total, else its count.</summary>
    private static long ListSlotTotal(List<Result> slots)
        => slots is ListSlotAccumulator bounded ? bounded.Supply.Total : slots.Count;

    /// <summary>
    /// The initial frame-buffer length of BOTH spine machines (<see cref="EvalExpressionSpineCounted"/>
    /// and its async twin), which grow it by doubling. Every entry into a machine allocates this
    /// buffer, and every delegated child that contains arithmetic is a new entry: <c>Sum(n) =
    /// if(n == 0, 0, n + Sum(n - 1))</c> starts three per level. Measured in November 2026 over the
    /// tutorial, language-spec, semantic-explorer, corpus-equivalence and invocation-route suites
    /// (about 1.58 million runs), 82% of the corpus-suite runs needed one frame and 98% at most two,
    /// so two frames cover the common case and a deeper spine pays a few small doublings.
    /// Implementation-only: evaluation order, decoration, charges and counts do not depend on it.
    /// </summary>
    private const int ExpressionSpineInitialFrameCapacity = 2;

    /// <summary>One in-progress spine node in <see cref="EvalExpressionSpineCounted"/>.</summary>
    private struct ExpressionSpineFrame(Expr node)
    {
        public readonly Expr Node = node;

        /// <summary>
        /// Unary/Binary: completed child count. Index: 0 while the receiver is in flight,
        /// then 1 + the position of the supplied selector being demanded. ListLiteral: next
        /// element index. Comparison: the index of the operand being evaluated (0 = the first
        /// operand, k = the operand of link k-1).
        /// </summary>
        public int Phase;

        /// <summary>
        /// Binary left value / Index RECEIVER value (demanded once, read by every selector) /
        /// Comparison PREVIOUS operand value (the left side of the next link — reused, never
        /// re-evaluated), once evaluated.
        /// </summary>
        public Result? FirstValue;

        /// <summary>Comparison: true once any link has compared false (the chain still runs to its end).</summary>
        public bool ComparisonFailed;

        /// <summary>
        /// ListLiteral element accumulator (exact written slots, spread already expanded) /
        /// Index accumulator of the values selected so far (allocated for two or more selectors).
        /// </summary>
        public List<Result>? ListItems;

        /// <summary>
        /// Index: the supply formed by <see cref="FormSelectionSupply"/> for a spread.
        /// Available ordinary selectors can use the written slots directly.
        /// </summary>
        public List<SuppliedSelector>? Selection;

        /// <summary>
        /// Index: the exact slice of a RETAINED COLLECTOR receiver (NEED-07,
        /// <see cref="WrittenCollectorSlice"/>), obtained without a VALUE demand; <see cref="FirstValue"/>
        /// then stays null and each selector reads one of these cells.
        /// </summary>
        public IReadOnlyList<NeedCell>? RetainedSlice;
    }

    /// <summary>
    /// Evaluates one maximal pure-expression spine with an explicit frame stack,
    /// replicating the recursive per-kind evaluation EXACTLY — child order, error
    /// decoration, spans, budget reservations, and emitted counts — while consuming
    /// O(1) CLR stack per spine node. Children that are not spine kinds are delegated
    /// to the ordinary recursive paths (one bounded frame layer; the structural
    /// preflight bounds how many such layers a path can alternate through).
    ///
    /// <para>Per-kind semantics preserved here (previously the recursive
    /// <c>Eval</c> cases and the former per-kind counted helpers):</para>
    /// <list type="bullet">
    ///   <item><b>Unary</b>: non-scalar values, including <c>()</c>, are rejected; strings are a
    ///   <see cref="EvalError.TypeMismatch"/> at the unary expression's span; operand
    ///   errors propagate untouched. Lean: <c>eval</c> unary case.</item>
    ///   <item><b>Binary</b>: the left operand, its error propagating untouched; then the
    ///   post-left decision (<see cref="DecideLogicalAfterLeftOperand"/>): <c>and</c> /
    ///   <c>or</c> SHORT-CIRCUIT — a left operand that is not a Boolean is rejected, and one
    ///   that decides the operator completes the frame, in both cases WITHOUT requesting the
    ///   right operand; otherwise the right operand, its error propagating untouched, then
    ///   <see cref="ApplyBinaryOperator"/> — where the empty sequence value is an
    ///   ORDINARY operand, not an identity (SYN-01). <c>xor</c> and the arithmetic operators
    ///   always evaluate both operands. Lean: <c>evalBinaryCounted</c>.</item>
    ///   <item><b>Comparison</b>: the first operand, then link by link — evaluate the
    ///   link's operand, compare the PREVIOUS operand's value with it through
    ///   <see cref="ApplyComparison"/> (every operand evaluated exactly once; the
    ///   previous VALUE is reused, never its expression), accumulate the verdict, and
    ///   continue: a <c>false</c> link never stops the chain (a chain is eager, unlike
    ///   <c>and</c> / <c>or</c>), an error does (later operands are not evaluated). Lean:
    ///   <c>evalComparisonCounted</c>.</item>
    ///   <item><b>Index</b> (variadic postfix selection <c>R[s1, …, sn]</c>): (1) the receiver,
    ///   ONCE, as a machine child — a receiver failure gains the selection's span when it has
    ///   none and ends it, even with no selector; (2) the selector supply is formed like a call's
    ///   (spreads and the transport of a parameter can fail in written order);
    ///   (3) each supplied selector LEFT TO RIGHT, one machine
    ///   transition each — an ordinary slot demanded as a machine child at its turn (its
    ///   suspended cell's first demand), a spread-formed cell demanded directly — validated and
    ///   selected through the ONE <see cref="SelectPosition"/>, the first failure ending the
    ///   selection (no later selector is demanded; a selector failure is positioned at its
    ///   written slot, else the selection); (4) the selected values captured by ordinary
    ///   normalization of the result grouping (<see cref="MakeCheckedSequenceCapture"/>: zero →
    ///   <c>()</c>, one → the value itself, several → one sequence kept whole) and RE-COUNTED as
    ///   one plain value (selection is a value boundary). Lean: the <c>.index</c> arm of
    ///   <c>evalCounted</c> (<c>selectWith</c>, <c>selectionResult</c>).</item>
    ///   <item><b>ListLiteral</b>: <see cref="EvalListLiteral"/> forms spreads and literal
    ///   constants during construction and supplies one deferred position per other
    ///   expression. The list reserves its cardinality and emits one value.
    ///   Lean: <c>evalListLiteralCounted</c>;
    ///   plain <c>Eval</c> is this function's value projection on both sides.</item>
    /// </list>
    /// </summary>
    private static EvalResult<CountedResult> EvalExpressionSpineCounted(
        Expr root,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        var frames = new ExpressionSpineFrame[ExpressionSpineInitialFrameCapacity];
        var frameCount = 0;
        frames[frameCount++] = new ExpressionSpineFrame(root);

        // The counted result most recently produced for the top frame's pending
        // child. Machine-kind children deliver here when their frame pops; delegated
        // children deliver here directly.
        CountedResult pendingChild = default;
        var hasPendingChild = false;

        while (true)
        {
            // Bulk pathological-work bound (see TryChargeExpressionNodeWork): the
            // machine bypasses ordinary dispatch for spine kinds, so each frame
            // transition contributes to the same cheap bulk-work counter.
            if (ctx.Budget.TryChargeExpressionNodeWork() is { } nodeWorkError)
                return nodeWorkError;

            ref var frame = ref frames[frameCount - 1];
            EvalResult<CountedResult>? completed = null;
            Expr? requestedChild = null;

            switch (frame.Node)
            {
                case Expr.Unary(var unaryOp, var operand):
                {
                    if (!hasPendingChild)
                    {
                        requestedChild = operand;
                        break;
                    }

                    hasPendingChild = false;
                    var unaryR = ApplyUnaryOperator(unaryOp, pendingChild.Value, frame.Node.Span);
                    completed = unaryR.IsError
                        ? unaryR.Error
                        : EvalResult<CountedResult>.Ok(new CountedResult(
                            unaryR.Value, unaryR.Value.ValueCount()));
                    break;
                }

                case Expr.Binary(var op, var left, var right):
                {
                    if (frame.Phase == 0)
                    {
                        if (!hasPendingChild)
                        {
                            requestedChild = left;
                            break;
                        }

                        hasPendingChild = false;
                        frame.FirstValue = pendingChild.Value;
                        // SHORT CIRCUIT: the left operand of `and` / `or` is judged before
                        // the right one is scheduled. A decided result — or the left
                        // operand's rejection — completes the frame here, and the right
                        // operand is never requested.
                        completed = CompleteBinaryAfterLeftOperand(op, left, right, pendingChild.Value, frame.Node.Span);
                        if (completed is not null)
                            break;

                        frame.Phase = 1;
                        requestedChild = right;
                        break;
                    }

                    hasPendingChild = false;
                    var binaryR = ApplyBinaryOperator(
                        op, left, right, frame.FirstValue!, pendingChild.Value, frame.Node.Span);
                    completed = binaryR.IsError
                        ? binaryR.Error
                        : EvalResult<CountedResult>.Ok(new CountedResult(
                            binaryR.Value, binaryR.Value.ValueCount()));
                    break;
                }

                case Expr.Comparison(var first, var links):
                {
                    if (frame.Phase == 0)
                    {
                        if (!hasPendingChild)
                        {
                            requestedChild = first;
                            break;
                        }

                        hasPendingChild = false;
                        frame.FirstValue = pendingChild.Value;
                        frame.Phase = 1;
                        if (links.Count == 0)
                        {
                            // A host-built chain with no links: its one operand was
                            // evaluated (exactly once, like every operand) and there is
                            // no comparison to fail.
                            completed = EvalResult<CountedResult>.Ok(new CountedResult(new Result.Bool(true), 1));
                            break;
                        }

                        requestedChild = links[0].Operand;
                        break;
                    }

                    // The operand of link (Phase - 1) just arrived: compare the PREVIOUS
                    // operand's value with it. An error ends the chain here (the
                    // remaining operands are never evaluated); a false link is recorded
                    // and the chain continues to its next operand.
                    hasPendingChild = false;
                    var link = links[frame.Phase - 1];
                    var previousOperand = frame.Phase == 1 ? first : links[frame.Phase - 2].Operand;
                    var linkRight = pendingChild.Value;
                    if (link.Op is ComparisonOp.Eq or ComparisonOp.Ne && ctx.Budget.HasLazyLists)
                    {
                        // EQUALITY COMPARES WHOLE VALUES (issue #204): both operands are
                        // materialized, the left one before the right one.
                        var wholeLeft = MaterializeValue(frame.FirstValue!, ctx, asynchronous: false).GetAwaiter().GetResult();
                        if (wholeLeft.IsError)
                        {
                            completed = wholeLeft.Error;
                            break;
                        }

                        var wholeRight = MaterializeValue(linkRight, ctx, asynchronous: false).GetAwaiter().GetResult();
                        if (wholeRight.IsError)
                        {
                            completed = wholeRight.Error;
                            break;
                        }

                        frame.FirstValue = wholeLeft.Value;
                        linkRight = wholeRight.Value;
                    }

                    var linkR = ApplyComparison(
                        link.Op, previousOperand, link.Operand, frame.FirstValue!, linkRight, frame.Node.Span, ctx);
                    if (linkR.IsError)
                    {
                        completed = linkR.Error;
                        break;
                    }

                    if (!linkR.Value)
                        frame.ComparisonFailed = true;
                    frame.FirstValue = linkRight;
                    frame.Phase++;
                    if (frame.Phase <= links.Count)
                    {
                        requestedChild = links[frame.Phase - 1].Operand;
                        break;
                    }

                    completed = EvalResult<CountedResult>.Ok(new CountedResult(new Result.Bool(!frame.ComparisonFailed), 1));
                    break;
                }

                case Expr.Index selection:
                {
                    if (frame.Phase == 0)
                    {
                        // (1) A retained collector's slice, without a VALUE demand; otherwise the
                        // receiver, once, through its ordinary value path.
                        if (!hasPendingChild)
                        {
                            if (EnterRetainedSelection(ref frame, WrittenCollectorSlice(selection.Target, ctx), ctx) is { } terminal)
                            {
                                completed = terminal;
                                break;
                            }

                            if (frame.RetainedSlice is null)
                            {
                                requestedChild = selection.Target;
                                break;
                            }
                        }
                        else
                        {
                            hasPendingChild = false;
                            frame.FirstValue = pendingChild.Value;
                        }

                        frame.Phase = 1;
                        if (RequiresSelectorFormation(selection.Selectors, ctx))
                        {
                            var formed = FormSelectionSupplySync(selection, ctx, valEnv);
                            if (formed.IsError)
                            {
                                completed = formed.Error;
                                break;
                            }

                            frame.Selection = formed.Value;
                        }
                    }

                    // (3) + (4): the supplied selectors left to right, then the capture.
                    completed = AdvanceSelection(ref frame, hasPendingChild ? pendingChild.Value : null, ctx, out requestedChild, out var selectorCell, out var viewIndex);
                    hasPendingChild = false;
                    if (selectorCell is not null)
                    {
                        var demanded = selectorCell.Demand();
                        completed = demanded.IsError
                            ? SelectorFailure(demanded.Error, frame)
                            : AdvanceSelection(ref frame, demanded.Value.Value, ctx, out requestedChild, out _, out viewIndex);
                    }

                    // A validated position of an argument view (S2), a retained collector or a list
                    // evaluated on demand (issue #204): read that ONE cell, demand it.
                    if (viewIndex >= 0)
                        completed = frame.RetainedSlice is { } retained
                            ? AcceptRetainedSelection(ref frame, retained[viewIndex].Demand(), ctx)
                            : frame.FirstValue is Result.ListValue { Lazy: { } positions }
                                ? SelectLazyPositionSync(ref frame, positions, viewIndex, ctx)
                                : SelectArgumentViewSync(ref frame, viewIndex, ctx);

                    break;
                }

                case Expr.ListLiteral(var elements):
                {
                    // LAZY COLLECTIONS (issue #204): the literal evaluates its explicit spreads and
                    // constants and DEFERS every other element, so it never requests a child
                    // frame — a nested literal is one deferred element of its parent.
                    completed = EvalListLiteral(elements, frame.Node.Span, ctx, valEnv);
                    break;
                }

                default:
                    throw new InvalidOperationException(
                        $"EvalExpressionSpineCounted received the non-spine node kind '{frame.Node.GetType()}'.");
            }

            if (requestedChild is not null)
            {
                if (IsExpressionSpineNode(requestedChild))
                {
                    if (frameCount == frames.Length)
                        Array.Resize(ref frames, frames.Length * 2);
                    frames[frameCount++] = new ExpressionSpineFrame(requestedChild);
                    continue;
                }

                // Delegated child: exactly the call the recursive code made — plain
                // Eval for unary/binary operands and selection receivers/selectors.
                // EvalListLiteral handles all list positions in the list arm above.
                var childR = Eval(requestedChild, ctx, valEnv);
                if (childR.IsError)
                {
                    completed = childR.Error;
                }
                else
                {
                    pendingChild = new CountedResult(childR.Value, childR.Value.ValueCount());
                    hasPendingChild = true;
                    continue;
                }
            }

            if (completed is not { } completedResult)
                continue;

            if (completedResult.IsError)
            {
                // Unwind exactly like the recursive returns: the frame whose child
                // failed applies its child-error decoration (an Index attaches its own
                // span), then returns the error to ITS parent, which decorates in turn. An error
                // produced by a frame's own apply step starts at that frame's parent.
                var error = completedResult.Error;
                var decorateTopFrame = requestedChild is not null;
                while (frameCount > 0)
                {
                    ref var unwound = ref frames[frameCount - 1];
                    if (decorateTopFrame)
                        error = DecorateSpineChildError(error, unwound);

                    decorateTopFrame = true;
                    frameCount--;
                }

                // The spine forms a value from SUBORDINATE computations: a missing output escaping
                // it is nested (Q-36; Lean: the operator, selection and list arms).
                return NestMissingOutput(error);
            }

            frameCount--;
            if (frameCount == 0)
                return completedResult;

            pendingChild = completedResult.Value;
            hasPendingChild = true;
        }
    }

    /// <summary>
    /// A Binary frame's completion once its LEFT operand has a value, shared by both machines:
    /// the counted form of the one post-left decision
    /// (<see cref="DecideLogicalAfterLeftOperand"/>). <c>null</c> when the right operand is
    /// needed; otherwise the frame's result — the Boolean that decided <c>and</c> / <c>or</c>,
    /// or the left operand's rejection — reached without requesting the right operand.
    /// <para>A helper that answers through the machines' existing <c>completed</c> local on
    /// purpose: a local of its own would be hoisted into the async twin's state machine in
    /// a Debug build and enlarge every expression-spine evaluation, arithmetic included.</para>
    /// </summary>
    private static EvalResult<CountedResult>? CompleteBinaryAfterLeftOperand(
        BinaryOp op,
        Expr left,
        Expr right,
        Result leftValue,
        SourceSpan? span)
    {
        if (DecideLogicalAfterLeftOperand(op, left, right, leftValue, span) is not { } decided)
            return null;

        if (decided.IsError)
            return decided.Error;

        return EvalResult<CountedResult>.Ok(new CountedResult(decided.Value, decided.Value.ValueCount()));
    }

    /// <summary>
    /// The decoration a spine frame applies to the error of its FAILED CHILD, shared by both
    /// machines: an <see cref="Expr.Index"/> attaches its own span to a failed receiver and the
    /// written slot of the selector in flight (else its own span) to a failed selector — each
    /// only when the error has no location yet. Every other spine kind passes its child's error
    /// on untouched.
    /// </summary>
    private static EvalError DecorateSpineChildError(EvalError error, in ExpressionSpineFrame frame)
        => frame.Node switch
        {
            Expr.Index selection => frame.Phase == 0
                ? AtSpanIfMissing(error, selection.Span)
                : SelectorFailure(error, frame),
            _ => error,
        };

    // ── Variadic postfix selection (shared by both spine machines) ─────────

    /// <summary>
    /// One supplied selector of a postfix selection: the written <paramref name="Slot"/> it came
    /// from — the location a failure reports — and, for an item an explicit spread slot formed
    /// (a Ready item or a transported collector cell), its <paramref name="Cell"/>. An ORDINARY
    /// slot has no cell: it is demanded as a machine child of the selection frame at its turn.
    /// </summary>
    private readonly record struct SuppliedSelector(Expr Slot, NeedCell? Cell);

    /// <summary>Spreads and unavailable parameter transports require ordered supply formation.
    /// In every other case the written slots already represent the complete supply.</summary>
    private static bool RequiresSelectorFormation(OutputBundle selectors, in EvalCtx ctx)
    {
        for (var i = 0; i < selectors.Count; i++)
        {
            var slot = selectors[i];
            if (slot is Expr.SequenceSpread
                || slot is Expr.Param(var name) && CapturedParameterActivation(name, ctx) is { IsUnavailable: true })
                return true;
        }

        return false;
    }

    /// <summary>
    /// The location of the supplied selector in flight (<see cref="ExpressionSpineFrame.Phase"/> - 1):
    /// its written slot, else the whole selection. Read lazily, so no span temporary lives in a
    /// machine frame.
    /// </summary>
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static EvalError SelectorFailure(EvalError error, in ExpressionSpineFrame frame)
    {
        var selection = (Expr.Index)frame.Node;
        var position = frame.Phase - 1;
        var slot = frame.Selection is { } supplied ? supplied[position].Slot : selection.Selectors[position];
        return AtSpanIfMissing(error, slot.Span ?? selection.Span);
    }

    /// <summary>
    /// One step of a postfix selection after its receiver is in hand — the ONE step both spine
    /// machines run. With <paramref name="arrived"/> (the value of the supplied selector in
    /// flight), the selector is validated and its position selected (<see cref="SelectPosition"/>);
    /// a failure ends the selection, and otherwise the next selector waits for the next machine
    /// transition. Without it, the next supplied selector is requested: an ordinary written slot
    /// as a machine child (<paramref name="requestedChild"/>), a spread-formed cell for the caller
    /// to demand (<paramref name="selectorCell"/>; the synchronous machine demands it inline, the
    /// async twin awaits it). After the last selector the selected values are captured
    /// (<see cref="CompleteSelection"/>). Returns the completed result, or null while the selection
    /// continues. Lean: <c>selectWith</c> then <c>selectionResult</c>.
    /// <para>An ARGUMENT VIEW receiver (CallReference S2) has no positional view of its own: the arrived
    /// selector is validated (<see cref="SelectorIndex"/>) BEFORE anything else, and the validated position
    /// is handed back in <paramref name="viewIndex"/> (otherwise -1) for the machine to read that ONE cell
    /// of the view's supply (<see cref="ArgumentViewSelectionCell"/>, then its demand) and accept its VALUE
    /// (<see cref="AcceptArgumentViewSelection"/>). Lean: <c>selectViewWith</c>.</para>
    /// </summary>
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static EvalResult<CountedResult>? AdvanceSelection(
        ref ExpressionSpineFrame frame, Result? arrived, EvalCtx ctx, out Expr? requestedChild, out NeedCell? selectorCell,
        out int viewIndex)
    {
        requestedChild = null;
        selectorCell = null;
        viewIndex = -1;
        var selection = (Expr.Index)frame.Node;
        var supplied = frame.Selection;
        var total = supplied?.Count ?? selection.Selectors.Count;
        if (arrived is not null)
        {
            var position = frame.Phase - 1;
            var slot = supplied is null ? selection.Selectors[position] : supplied[position].Slot;
            if (frame.RetainedSlice is { } retained)
            {
                // A retained collector's position is validated before its ONE element is demanded.
                var retainedR = SelectorIndex(arrived, slot, selection);
                if (retainedR.IsError)
                    return retainedR.Error;
                if (retainedR.Value >= retained.Count)
                    return new EvalError.BadIndex { Span = slot.Span ?? selection.Span };
                viewIndex = retainedR.Value;
                return null;
            }

            if (IsArgumentView(frame.FirstValue!))
            {
                var indexR = SelectorIndex(arrived, slot, selection);
                if (indexR.IsError)
                    return indexR.Error;
                viewIndex = indexR.Value;
                return null;
            }

            if (frame.FirstValue is Result.ListValue { Lazy: not null })
            {
                // A LIST EVALUATED ON DEMAND (issue #204): the selector is validated here; the
                // machine then finds the position it names and reads ONLY that position.
                var positionR = SelectorIndex(arrived, slot, selection);
                if (positionR.IsError)
                    return positionR.Error;
                viewIndex = positionR.Value;
                return null;
            }

            var selectedR = SelectPosition(frame.FirstValue!, arrived, slot, selection);
            if (selectedR.IsError)
                return selectedR.Error;

            return AcceptSelected(ref frame, selectedR.Value, total, ctx, selection);
        }

        if (frame.Phase - 1 < total)
        {
            var next = supplied is null ? new SuppliedSelector(selection.Selectors[frame.Phase - 1], null) : supplied[frame.Phase - 1];
            if (next.Cell is { } cell)
                selectorCell = cell;
            else
                requestedChild = next.Slot;
            return null;
        }

        return CompleteSelection(frame.ListItems, ctx, selection);
    }

    /// <summary>
    /// The synchronous machine's read of ONE validated position of a list evaluated on demand
    /// (issue #204): the position is found — a bounds check against a known cardinality, or
    /// discovery up to it — and only it is read. Lean: <c>selectPositionsWith</c>.
    /// </summary>
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static EvalResult<CountedResult>? SelectLazyPositionSync(
        ref ExpressionSpineFrame frame, LazyList positions, int index, EvalCtx ctx)
        => AcceptLazySelection(ref frame, ReadLazyPosition(positions, index, asynchronous: false).GetAwaiter().GetResult(), ctx);

    /// <summary>
    /// The VALUE of position <paramref name="index"/> of a list evaluated on demand, or the
    /// missing-position failure when the list has no such position.
    /// </summary>
    private static async ValueTask<EvalResult<Result>> ReadLazyPosition(LazyList positions, int index, bool asynchronous)
    {
        FoldTrampoline.ForkHostScope();
        var has = await HasPosition(positions, index, asynchronous).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (has.IsError) return has.Error;
        if (!has.Value) return new EvalError.BadIndex();
        return await ForcePosition(positions.Slot(index), asynchronous).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
    }

    /// <summary>Accepts the read position of a lazy list; a failure is positioned at the selector in flight.</summary>
    private static EvalResult<CountedResult>? AcceptLazySelection(
        ref ExpressionSpineFrame frame, EvalResult<Result> read, EvalCtx ctx)
    {
        if (read.IsError)
            return SelectorFailure(read.Error, frame);
        var selection = (Expr.Index)frame.Node;
        var total = frame.Selection?.Count ?? selection.Selectors.Count;
        return AcceptSelected(ref frame, read.Value, total, ctx, selection);
    }

    /// <summary>
    /// Records one selected value: a single selection is the value itself; otherwise it joins the
    /// accumulator and every further selector takes its own machine transition (its own budget
    /// checkpoint), and after the last the selected values are captured.
    /// </summary>
    private static EvalResult<CountedResult>? AcceptSelected(
        ref ExpressionSpineFrame frame, Result selected, int total, EvalCtx ctx, Expr.Index selection)
    {
        frame.Phase++;
        // One selector: the selected value itself, with no accumulator.
        if (total == 1)
            return CountValue(selected);

        (frame.ListItems ??= new List<Result>(Math.Min(total, 16))).Add(selected);
        if (frame.Phase - 1 < total)
            return null;
        return CompleteSelection(frame.ListItems, ctx, selection);
    }

    /// <summary>
    /// The cell an ARGUMENT VIEW selection reads at the validated position <paramref name="index"/>
    /// (CallReference S2), from the view's cells (the plan's one sticky supply,
    /// <see cref="PrepareArgumentView"/>); a failure is positioned at the selector in flight. The cell is
    /// returned undemanded: the machine demands exactly it. Lean: the supply read of <c>selectViewWith</c>.
    /// </summary>
    private static EvalResult<NeedCell> ArgumentViewSelectionCell(
        EvalResult<IReadOnlyList<NeedCell>> cells, int index, in ExpressionSpineFrame frame)
    {
        if (cells.IsError)
            return SelectorFailure(cells.Error, frame);
        var selection = (Expr.Index)frame.Node;
        var position = frame.Phase - 1;
        var slot = frame.Selection is { } supplied ? supplied[position].Slot : selection.Selectors[position];
        return ArgumentViewSelectedCell(cells.Value, index, slot, selection);
    }

    /// <summary>
    /// The synchronous machine's argument-view selection step (CallReference S2): the view's cells, the
    /// ONE cell at the validated position, its demand, then its acceptance. Out of line so the spine
    /// machine's frame keeps its size.
    /// </summary>
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static EvalResult<CountedResult>? SelectArgumentViewSync(ref ExpressionSpineFrame frame, int index, EvalCtx ctx)
    {
        var view = (Result.CallReference)frame.FirstValue!;
        var cell = ArgumentViewSelectionCell(PrepareArgumentView(view, ctx), index, frame);
        if (cell.IsError)
            return cell.Error;
        return AcceptArgumentViewSelection(ref frame, cell.Value.Demand(), ctx);
    }

    /// <summary>
    /// Accepts the demanded VALUE of an argument-view selection's cell (CallReference S2): the run's
    /// continuation is observed again (a cell demand never absorbs a terminal run), a failure is
    /// positioned at the selector in flight, and the value is selected whole.
    /// </summary>
    private static EvalResult<CountedResult>? AcceptArgumentViewSelection(
        ref ExpressionSpineFrame frame, EvalResult<CountedResult> demanded, EvalCtx ctx)
    {
        if (demanded.IsError)
            return SelectorFailure(demanded.Error, frame);
        if (CheckCallReferenceOwnership((Result.CallReference)frame.FirstValue!, ctx) is { } terminal)
            return terminal;
        var selection = (Expr.Index)frame.Node;
        var total = frame.Selection?.Count ?? selection.Selectors.Count;
        return AcceptSelected(ref frame, demanded.Value.Value, total, ctx, selection);
    }

    /// <summary>
    /// Records a selection's retained receiver (NEED-07; a <c>null</c> slice leaves the ordinary path) and
    /// observes its entry checks, which no element demand may supply. Out of line so the spine machine's
    /// frame keeps its size.
    /// </summary>
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static EvalError? EnterRetainedSelection(ref ExpressionSpineFrame frame, IReadOnlyList<NeedCell>? slice, EvalCtx ctx)
    {
        if (slice is null)
            return null;
        frame.RetainedSlice = slice;
        return RetainedObservationTerminal(ctx);
    }

    /// <summary>
    /// Accepts the demanded VALUE of a retained collector's selected element (NEED-07): a failure is the
    /// element's own, nested in the selection as the whole list's construction nested it and located at
    /// the selection when it carries no location; the run's continuation is observed again, and the
    /// value is selected whole. Lean: <c>selectViewWith</c> under the <c>.index</c> arm's nesting.
    /// </summary>
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static EvalResult<CountedResult>? AcceptRetainedSelection(
        ref ExpressionSpineFrame frame, EvalResult<CountedResult> demanded, EvalCtx ctx)
    {
        var selection = (Expr.Index)frame.Node;
        if (demanded.IsError)
            return AtSpanIfMissing(NestMissingOutput(demanded.Error), selection.Span);
        if (RetainedObservationTerminal(ctx) is { } terminal)
            return terminal;
        var total = frame.Selection?.Count ?? selection.Selectors.Count;
        return AcceptSelected(ref frame, demanded.Value.Value, total, ctx, selection);
    }

    /// <summary>
    /// The value of a completed selection: the selected values captured by ordinary sequence
    /// normalization of the RESULT GROUPING only (<see cref="MakeCheckedSequenceCapture"/>, which
    /// reserves only what it stores) — zero selections are <c>()</c>, one is the selected value
    /// itself, several are ONE sequence of the selected values kept whole (a selected <c>()</c> or
    /// <c>[]</c> stays an element) — re-counted at the value boundary. No record of the selector count
    /// survives. Lean: <c>selectionResult</c>.
    /// </summary>
    private static EvalResult<CountedResult> CompleteSelection(List<Result>? selected, EvalCtx ctx, Expr.Index selection)
        => CountValue(MakeCheckedSequenceCapture(ctx, (IReadOnlyList<Result>?)selected ?? [], selection.Span));

    /// <summary>
    /// THE check of ONE supplied selector against the receiver — the retired colon form's rules,
    /// unchanged: a selector VALUE that is not a number is the kind failure <c>TypeMismatch</c>
    /// (<see cref="ExpectInt"/>); a number naming no position — fractional, negative, NaN or
    /// infinite, beyond any host position, or past the receiver's immediate positional view
    /// (<see cref="Result.Index"/> over <see cref="Result.ProjectionItems"/>, the view
    /// <c>count</c>, <c>first</c> and <c>last</c> read) — is <c>BadIndex</c>. The stored element is
    /// returned whole, never opened. A failure is positioned at <paramref name="slot"/>, else the
    /// <paramref name="selection"/>. Non-evaluating, so it serves both machines. Lean:
    /// <c>selectPosition</c>.
    /// </summary>
    [MethodImpl(MethodImplOptions.NoInlining)]
    internal static EvalResult<Result> SelectPosition(Result receiver, Result selector, Expr slot, Expr selection)
    {
        // An argument view's positions are its supply's cells, read by the machine (S2), never here.
        if (IsArgumentView(receiver))
            throw new InvalidOperationException("An argument view receiver is selected through its cells.");
        // ExpectInt reports a TypeMismatch from a Result and so has no span of its own.
        var nR = ExpectInt(selector);
        if (nR.IsError)
            return AtSpanIfMissing(nR.Error, slot.Span ?? selection.Span);

        var n = nR.Value;
        // IsInteger is false for NaN and the infinities, so a non-finite selector is the same
        // out-of-range badIndex as a fractional one. Lean models the selector as an unbounded
        // integer and reports badIndex for any position past the receiver's view; a selector
        // beyond int range can never be in range, so it is the same out-of-range error rather
        // than a host overflow.
        var selected = Decimal128.IsInteger(n) && n >= 0 && n <= int.MaxValue
            ? receiver.Index((int)n)
            : null;
        return selected is null
            ? new EvalError.BadIndex { Span = slot.Span ?? selection.Span }
            : EvalResult<Result>.Ok(selected);
    }

    /// <summary>
    /// The receiver-independent half of <see cref="SelectPosition"/> (CallReference S2), run for an
    /// argument view BEFORE its supply is read: a selector VALUE that is not a number is the kind failure
    /// <c>TypeMismatch</c>, and a number that names no position of ANY receiver — fractional, negative,
    /// NaN or infinite — is <c>BadIndex</c>. A whole number beyond host positions is clamped to
    /// <see cref="int.MaxValue"/>, past every supply, so it is decided by the supply exactly as Lean's
    /// unbounded index is. Lean: <c>selectorIndex</c>.
    /// </summary>
    private static EvalResult<int> SelectorIndex(Result selector, Expr slot, Expr selection)
    {
        var nR = ExpectInt(selector);
        if (nR.IsError)
            return AtSpanIfMissing(nR.Error, slot.Span ?? selection.Span);

        var n = nR.Value;
        if (!Decimal128.IsInteger(n) || n < 0)
            return new EvalError.BadIndex { Span = slot.Span ?? selection.Span };
        return EvalResult<int>.Ok(n <= int.MaxValue ? (int)n : int.MaxValue);
    }

    // ── Main eval ───────────────────────────────────────────────────────────

    /// <summary>
    /// Test seams for exact diagnostic-span contracts on one prebuilt expression.
    /// Each call gets a fresh empty context (own budget); no structural preflight
    /// runs, so callers own the depth of what they build.
    /// </summary>
    internal static EvalResult<Result> EvalExpressionForTesting(Expr expr)
        => Eval(expr, EvalCtx.Empty, []);

    internal static EvalResult<CountedResult> EvalCountedExpressionForTesting(Expr expr)
        => EvalCounted(expr, EvalCtx.Empty, []);

    /// <summary>
    /// Counted parameter-reference evaluation — the CANONICAL Param dispatch
    /// shared by both dispatcher spellings (the plain <see cref="Eval"/> arm
    /// projects its value, so the dual-view rules exist once).
    /// Lookup order (Lean: <c>evalCounted</c> Param(x)):
    /// 0. NeedEnv (Model C): the parameter's supplied cell (<see cref="NeedCell"/>). The
    ///    read DEMANDS it: the first VALUE demand evaluates the supplied computation once,
    ///    and every later read reuses that completed outcome, a failure included.
    ///    AT-MOST-ONCE ARGUMENT VALUE EVALUATION (Q-01, September 2026): the read never
    ///    evaluates the algorithm channel, so a failure cannot heal, the argument's effects
    ///    and random draws never repeat, and every read of the parameter in one activation
    ///    observes the same outcome.
    /// 1. ValEnv (ordinary value meaning)
    /// 2. Otherwise the name is unbound: <see cref="EvalError.UnknownName"/> at the read
    ///    (<see cref="UnboundParameter"/>). A captured parameter whose lexical owner has no usable
    ///    activation is unbound by construction (<see cref="CapturedParameterActivation"/>): the read
    ///    never falls back to a caller's tiers (captured reads are lexical-only; the rule of EXPORTED-DETACHED,
    ///    November 2026, that the owner decision of 2026-12-12 kept when it replaced detached evaluation).
    /// (The legacy counted and algorithm-channel tiers that sat between them had no
    /// production writer and were retired on 2026-10-13 with their Lean counterparts.)
    /// </summary>
    // Frame-size discipline for the two name dispatches of the Eval / EvalCounted spines: the
    // expression's span (a 20-byte value as SourceSpan?) is read in these small non-inlined
    // frames, so a Call-recursion level's EvalCounted frame carries no span copy for arms it
    // did not take (see the parser's leaf-frame helpers for the measured effect).
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static EvalResult<CountedResult> EvalParamCountedOf(Expr expr, string name, EvalCtx ctx, ValEnv valEnv)
        => EvalParamCounted(name, expr.Span, ctx, valEnv);

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static EvalResult<CountedResult> EvalResolveCountedOf(Expr.Resolve reference, EvalCtx ctx, ValEnv valEnv)
        => EvalResolveCounted(reference, reference.Span, ctx, valEnv);

    private static EvalResult<CountedResult> EvalParamCounted(
        string name,
        SourceSpan? span,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        ctx = ParameterContext(name, ctx, ref valEnv);
        if (LookupNeed(ctx.NeedEnv, name) is { } need)
            return DemandParameter(need, need.Demand(), name, span);

        var val = LookupVal(valEnv, name);
        if (val is not null)
            return EvalResult<CountedResult>.Ok(new CountedResult(val, val.ValueCount()));

        return UnboundParameter(name, span);
    }

    /// <summary>
    /// The value outcome of a parameter whose supplied computation FAILED its one value
    /// evaluation (its cell's first VALUE demand, <see cref="NeedCell"/>): that failure,
    /// reported the way a value-position read reports a parameter's failure — an
    /// output-less argument is the PARAMETER's failure
    /// (<see cref="WithParameterContextOnMissingOutput"/>), and the read's location is
    /// attached only when the failure carries none. This is never an evaluation
    /// (AT-MOST-ONCE ARGUMENT VALUE EVALUATION).
    /// Lean: the <c>.param</c> arm of <c>evalCounted</c>.
    /// </summary>
    private static EvalError ParameterSlotFailure(string name, SourceSpan? span, EvalError slotFailure)
        => WithParameterContextOnMissingOutput(name, span, EvalResult<Result>.Err(slotFailure)).Error;

    /// <summary>
    /// A parameter whose value is demanded and whose argument supplied no output is
    /// reported as that PARAMETER's failure (the argument the caller supplied has no
    /// output), so the enclosing call context never reads as if the callee itself had
    /// none. Any other outcome keeps the plain span attachment.
    ///
    /// <para>A BARE missing output is the parameter's only when it is the argument's own
    /// (<see cref="IsOwnForBlame"/>); a nested one is someone else's and keeps the plain span
    /// attachment. The written argument's F5 frame is re-labeled as before, whatever its origin
    /// (the F5 blame of a written argument is deliberately origin-independent).</para>
    /// </summary>
    private static EvalResult<Result> WithParameterContextOnMissingOutput(string name, SourceSpan? span, EvalResult<Result> result)
    {
        if (!result.IsError) return result;
        var failure = result.Error is EvalError.WithContext { ErrorContext: ArgumentEvaluationContext, Inner: EvalError.MissingOutput argumentMissing }
            ? argumentMissing
            : result.Error is EvalError.MissingOutput missing && IsOwnForBlame(missing) ? missing : null;
        return failure is not null
            ? EvalResult<Result>.Err(new EvalError.WithContext(new ParameterEvaluationContext(name), failure) { Span = failure.Span ?? span })
            : WithSpan(span, result);
    }

    /// <summary>
    /// Counted lexical property-reference evaluation — the CANONICAL Resolve
    /// dispatch shared by both dispatcher spellings (the plain
    /// <see cref="Eval"/> arm projects its value). Resolution goes through the
    /// canonical binding-carrying <see cref="LookupLexical"/> chain, and
    /// zero-argument access re-counts at the property value boundary. A rejected
    /// demand carries the written reference's own diagnostic note
    /// (<see cref="WithForwardingGap"/>); resolution and evaluation read only its name.
    /// Lean: <c>evalCounted</c> Resolve(n).
    /// </summary>
    private static EvalResult<CountedResult> EvalResolveCounted(
        Expr.Resolve reference,
        SourceSpan? span,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        var name = reference.Name;
        if (ctx.CallStack.Count == 0)
            return new EvalError.UnknownName(name) { Span = span };

        // OD-E (M4★): an alias binding reads its VALUE terminal — the terminal binding's own entry, or a
        // runtime-target alias's binding cell — never an entry of its own.
        var resolvedR = LookupLexicalForValue(ctx.CallStack[0], name, ctx);
        if (resolvedR.IsError)
            return AtSpanIfMissing(resolvedR.Error, span);

        if (resolvedR.Value.ResolvedAlgorithm is not Algorithm.Alias
            && ZeroArgumentValueDemandRejection(ZeroArgumentDemandShape.Property, name, span, resolvedR.Value.ResolvedAlgorithm) is { } rejection)
            return WithForwardingGap(rejection, reference);

        // The property that lacks output is the TERMINAL binding a reference reads (M4★: a transparent
        // reference is its target), so the report names it — the written name for any other binding.
        // An ordinary binding keeps its direct frame chain on this recursive path (FRAME-SIZE DISCIPLINE: an
        // alias read takes the out-of-line helper, which adds a frame per level).
        var propertyR = WithPropertyContextOnMissingOutput(resolvedR.Value.Binding.Name, span, resolvedR.Value.ResolvedAlgorithm,
            resolvedR.Value is { ResolvedAlgorithm: not Algorithm.Alias, CrossesCarrier: false }
                ? EvalZeroArgPropertyAccessCounted(resolvedR.Value, ctx, valEnv)
                : ReadValueBindingCounted(resolvedR.Value, ctx, valEnv));
        return propertyR.IsError
            ? propertyR.Error
            : EvalResult<CountedResult>.Ok(new CountedResult(
                propertyR.Value.Value,
                propertyR.Value.Value.ValueCount()));
    }

    /// <summary>
    /// Evaluates a proven leaf without charging a dispatch checkpoint. Each caller
    /// has already charged through its Eval/EvalCounted head (sync or async).
    /// String construction still performs its normal resource checks and tracking.
    /// </summary>
    private static EvalResult<Result> EvalLeafUncharged(Expr expr, EvalCtx ctx)
    {
        switch (expr)
        {
            case Expr.Num(var n):
                return EvalResult<Result>.Ok(new Result.Atom(n));

            case Expr.StringLiteral(var s):
                return MakeStringResult(ctx, s, expr.Span);

            case Expr.BoolLiteral(var b):
                return EvalResult<Result>.Ok(new Result.Bool(b));

            case Expr.Grace:
                return new EvalError.IllegalInEval(ExprKind(expr)) { Span = expr.Span };

            default:
                throw new InvalidOperationException($"Uncharged leaf evaluation cannot dispatch '{expr.GetType().Name}'.");
        }
    }

    /// <summary>
    /// Plain expression dispatch. Recursive variants project the counted-canonical
    /// per-variant helpers. Leaves and native dispatch are shared implementations;
    /// counted heads enter those directly after charging, never through this head.
    /// NativeCall can demand argument algorithms and has its own async twin.
    /// Lean: eval is the total value projection of evalCounted.
    /// </summary>
    private static EvalResult<Result> Eval(
        Expr expr,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        // Structural nesting charges no dynamic invocation depth; the pre-evaluation
        // structural preflight (AstStructuralPreflight) bounds every accepted tree to
        // EvaluationLimits.MaxSupportedAstDepth before evaluation begins, and the
        // pure-expression composite kinds (unary, binary, index, list literal) and
        // spread chains evaluate ITERATIVELY, so recursion here grows only
        // at algorithm boundaries (blocks, calls, dot-calls) — the shapes the ceiling
        // is calibrated against. Deliberately NO TryEnsureSufficientExecutionStack
        // probe here: the runtime's conservative reserve (its size depends on the
        // runtime and platform and is not a KatLang guarantee) makes a per-node probe
        // reject deep parser-produced programs that complete fine today (measured: a
        // 288-level bracket nesting). EvalOutputRowsPreparedCore and its async twin
        // probe per row loop, where static nesting multiplied by dynamic recursion
        // would otherwise descend uncharged between two chokepoint probes.
        // Bulk pathological-work bound (see TryChargeExpressionNodeWork).
        if (ctx.Budget.TryChargeExpressionNodeWork() is { } nodeWorkError)
            return nodeWorkError;

        return expr switch
        {
            Expr.Num or Expr.StringLiteral or Expr.BoolLiteral => EvalLeafUncharged(expr, ctx),

            // Value projection of the canonical counted Param dispatch
            // (dual-view lookup order documented on EvalParamCounted).
            Expr.Param(var name) => ProjectCountedValue(EvalParamCountedOf(expr, name, ctx, valEnv)),

            // Unary, binary, comparison-chain, index, and list-literal
            // spines evaluate iteratively; the machine preserves operand validation, error
            // propagation, and spans through the shared unary, binary, and comparison
            // applications, and owns the index-expression span. ONE arm for every spine
            // kind: in a Debug frame each call site holds its own struct return
            // temporaries, and this frame recurs once per algorithm boundary (frame-size
            // discipline).
            Expr.Unary or Expr.Binary or Expr.Comparison or Expr.Index or Expr.ListLiteral
                => ProjectCountedValue(EvalExpressionSpineCounted(expr, ctx, valEnv)),

            Expr.EmptySequence => EvalResult<Result>.Ok(BuildEmptySequenceValue()),

            Expr.SequenceSpread => ProjectCountedValue(EvalSequenceSpreadCounted(expr, ctx, valEnv)),

            Expr.AlgorithmExpr(var alg) => EvalAlgorithmExprValue(expr, alg, ctx, valEnv),

            Expr.Capture(var captureBody) => WithPreferredSpanOf(
                expr, captureBody, EvalCaptureValue(captureBody, ctx, valEnv)),

            // Value projection of the canonical counted Resolve dispatch.
            Expr.Resolve reference => ProjectCountedValue(EvalResolveCountedOf(reference, ctx, valEnv)),

            // Lean: eval (.dotMember o n fallback mode argsOpt) => withCtx (CtxMsg.dotCall o n) do evalDotCall
            // (the context — which renders the receiver's name — is built only on error).
            Expr.DotCall dotCallExpr => WithSpanOf(expr, WithDotCallCtx(dotCallExpr, ctx,
                WithOutputSpreadNotes(dotCallExpr, EvalDotCall(dotCallExpr, ctx, valEnv)))),

            Expr.Call(var func, var callArgs) => WithSpanOf(expr,
                EvalCallExpr(func, callArgs, ctx, valEnv)),

            Expr.NativeCall(var fnName, var argNames) => EvalNativeCall(fnName, argNames, ctx, valEnv),

            Expr.Grace => EvalLeafUncharged(expr, ctx),
        };
    }

    /// <summary>
    /// A scope-owning algorithm expression in VALUE position, shared by the plain,
    /// counted, and (mirrored) async dispatches: the block is wired to the caller,
    /// a parameterized block is the ordinary zero-argument value-demand rejection,
    /// and otherwise its output is evaluated under the block's span.
    /// </summary>
    private static EvalResult<Result> EvalAlgorithmExprValue(
        Expr expr,
        Algorithm alg,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        if (alg is Algorithm.Alias)
            return EvalInlineAliasValue(expr, alg, ctx, valEnv);

        var wired = WireToCaller(ctx, alg);
        var blockSpan = PreferExpressionSpan(expr.Span, wired.Output);
        if (ZeroArgumentValueDemandRejection(ZeroArgumentDemandShape.Block, name: null, blockSpan, wired) is { } rejection)
            return rejection;
        return WithSpan(blockSpan, EvalZeroArgumentDemandOutput(wired, ctx, valEnv));
    }

    /// <summary>
    /// Evaluate an expression together with the number of top-level values it
    /// emits at the current algorithm boundary.
    /// Calls, name resolution, and collection builtins are value boundaries: they
    /// emit <c>Result.ValueCount</c> of the result value (one value for a
    /// non-empty result), so a multi-output body/collection is observed as one
    /// sequence value and only caller-site <c>spread</c> re-spreads it.
    /// Block expressions count as one sequence value when non-empty. Spread
    /// emits the immediate spread items of its operand. All other value
    /// expressions emit either zero values (empty result) or one value.
    /// Lean: <c>evalCounted</c>.
    /// </summary>
    internal static EvalResult<CountedResult> EvalCounted(
        Expr expr,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        // Bulk pathological-work bound (see TryChargeExpressionNodeWork): free for
        // small ordinary programs, but a reference-shared (DAG-shaped) host tree that
        // re-evaluates 2^n occurrences of 25 nodes now consults the step budget.
        if (ctx.Budget.TryChargeExpressionNodeWork() is { } nodeWorkError)
            return nodeWorkError;

        // Compiler-exhaustive over the closed Expr hierarchy — MIRRORED case for case by
        // EvalCountedAsync. A new variant is a build error here until it is given a
        // counted case (or joins the proven-leaf group at the end), so it can never
        // silently take a plain value with a single-value count and erase multi-item
        // emission.
        return expr switch
        {
            Expr.Param(var name) => EvalParamCountedOf(expr, name, ctx, valEnv),

            Expr.SequenceSpread => EvalSequenceSpreadCounted(expr, ctx, valEnv),

            // The spine kinds share ONE arm (one call site in this recursive frame); the
            // spine machine owns the index-expression span.
            Expr.Unary or Expr.Binary or Expr.Comparison or Expr.Index or Expr.ListLiteral
                => EvalExpressionSpineCounted(expr, ctx, valEnv),

            Expr.EmptySequence => CountValue(BuildEmptySequenceValue()),

            Expr.AlgorithmExpr(var alg) => CountValue(EvalAlgorithmExprValue(expr, alg, ctx, valEnv)),

            // A capture in value position is a value boundary: the body's
            // supply is captured to one canonical value and re-counted as
            // that value's ValueCount.
            Expr.Capture(var captureBody) => CountValue(WithPreferredSpanOf(
                expr, captureBody, EvalCaptureValue(captureBody, ctx, valEnv))),

            Expr.Resolve reference => EvalResolveCountedOf(reference, ctx, valEnv),

            Expr.DotCall dotCallExpr => WithSpanOf(expr, WithDotCallCtx(dotCallExpr, ctx,
                WithOutputSpreadNotes(dotCallExpr, EvalDotCallCounted(dotCallExpr, ctx, valEnv)))),

            Expr.Call(var func, var callArgs) => WithSpanOf(expr,
                EvalCallCountedExpr(func, callArgs, ctx, valEnv)),

            // This head already charged the dispatch checkpoint. Enter the shared
            // implementations directly, never through the charging plain Eval head.
            // NativeCall is recursive: its parameter reads can demand algorithms,
            // so the async counted dispatcher uses EvalNativeCallAsync.
            Expr.NativeCall(var nativeFnName, var nativeArgNames)
                => CountValue(EvalNativeCall(nativeFnName, nativeArgNames, ctx, valEnv)),

            // PROVEN LEAVES — the only kinds the async twin may delegate to the
            // synchronous leaf core: none evaluates a child expression.
            Expr.Num or Expr.StringLiteral or Expr.BoolLiteral or Expr.Grace => CountValue(EvalLeafUncharged(expr, ctx)),
        };
    }

    private static EvalResult<Result> EvalNativeCall(
        string fnName,
        IReadOnlyList<string> argNames,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        // Host-operation dispatch precedes the built-in switch. Host wrapper bodies
        // carry the "host:"-prefixed native name (a spelling no built-in native uses,
        // since ':' cannot appear in an identifier), so registered host operations and
        // built-in Math natives can never collide. An unregistered host-prefixed name —
        // a host-built AST evaluated without its configuration — falls through to the
        // ordinary unknown-native-function error below.
        if (ctx.Budget.HostOperations is { } hostOperations
            && fnName.StartsWith(HostOperations.NativeNamePrefix, StringComparison.Ordinal)
            && hostOperations.TryGetByNativeName(fnName, out var hostOperation))
        {
            return InvokeSynchronousHostOperation(hostOperation, argNames, ctx, valEnv);
        }

        return ApplyMathNativeCall(fnName, argNames, ctx, valEnv);
    }

    /// <summary>
    /// Reads one Math native's declared arguments from the wrapper's bound
    /// parameter environments in declaration order. Each must be numeric and a
    /// random bound must also pass its domain check before the next read.
    /// <see cref="ApplyMathNative"/> then applies the native.
    /// Lookup is the shared native-argument read
    /// (<see cref="LookupNativeArgument"/>), which is the ordinary
    /// <see cref="Expr.Param"/> value read; the numeric constraint applies to
    /// the value that read produced. The arguments live only for this call, which
    /// is all <see cref="ApplyMathNative"/> reads them for: every registry member
    /// takes one or two, held in this frame; a longer, host-built list keeps one
    /// array. The original count bounds storage and supplies the arity. Each loop test reads
    /// the live name count because a host argument can edit its list during demand.
    /// </summary>
    private static EvalResult<Result> ApplyMathNativeCall(
        string fnName,
        IReadOnlyList<string> argNames,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        var count = argNames.Count;
        var held = new MathNativeArgumentPair();
        var wide = (uint)count > MathNativeArgumentPair.Capacity ? new Decimal128[count] : null;
        for (var i = 0; i < argNames.Count; i++)
        {
            var valR = LookupNativeArgument(ctx, valEnv, argNames[i]);
            if (valR.IsError) return valR.Error;
            // The ONE numeric coercion (strings and Booleans are value-kind
            // errors, and so is every other non-numeric shape, Q-27), shared with the twin.
            var numR = ExpectInt(valR.Value);
            if (numR.IsError) return numR.Error;
            // Only a bound pair has this domain. Malformed host signatures keep the
            // ordinary argument reads and the registry arity gate in ApplyMathNative.
            if (count == 2 && RandomBoundError(fnName, numR.Value) is { } invalid) return invalid;
            if (wide is not null) wide[i] = numR.Value;
            else ((Span<Decimal128>)held)[..count][i] = numR.Value;
        }

        return ApplyHeldMathNative(fnName, in held, wide, count, ctx.Budget.RandomSource);
    }

    /// <summary>The inline storage of a Math native call's one or two arguments (<see cref="ApplyMathNativeCall"/>).</summary>
    [System.Runtime.CompilerServices.InlineArray(Capacity)]
    private struct MathNativeArgumentPair
    {
        internal const int Capacity = 2;
        private Decimal128 _element;
    }

    // The held arguments as ApplyMathNative's span, built out of line: the reading frame, which stays
    // live while an argument read recurses, keeps only the pair, not the span temporaries.
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static EvalResult<Result> ApplyHeldMathNative(
        string fnName, in MathNativeArgumentPair held, Decimal128[]? wide, int count, RandomSource randomSource)
        => ApplyMathNative(fnName, wide ?? ((ReadOnlySpan<Decimal128>)held)[..count], randomSource);

    // RAND-03 checks each numeric bound before demanding the next. IsInteger also
    // rejects infinities and NaN, keeping RandomInt's whole-number diagnostic.
    private static EvalError? RandomBoundError(string fnName, Decimal128 bound) => fnName switch
    {
        "Random" when !Decimal128.IsFinite(bound) =>
            new EvalError.IllegalInEval("Math.Random bounds must be finite numbers"),
        "RandomInt" when !Decimal128.IsInteger(bound) =>
            new EvalError.IllegalInEval("Math.RandomInt bounds must be whole numbers"),
        "RandomInt" when Decimal128.Abs(bound) > MaxExactRangeBound =>
            new EvalError.IllegalInEval("Math.RandomInt bounds must not exceed 1e34 in magnitude"),
        _ => null,
    };

    /// <summary>
    /// Applies one Math native to its already-read numeric arguments. It evaluates
    /// nothing, reads no environment and keeps no argument; its only non-argument input is the run's
    /// random stream, passed EXPLICITLY (never a static or shared fallback) and
    /// consumed only by the two random members, which draw from it in evaluation
    /// order after validating their bounds. The synchronous dispatch and its async
    /// twin both hand over <c>ctx.Budget.RandomSource</c> and share this ONE
    /// implementation, so neither the member set nor the draw order can drift
    /// between them.
    /// </summary>
    internal static EvalResult<Result> ApplyMathNative(string fnName, ReadOnlySpan<Decimal128> args, RandomSource randomSource)
    {
        // Host-AST arity gate (bug-hunt B5a). `Expr.NativeCall` is publicly
        // host-constructible, and the arms below read FIXED argument positions
        // (args[0], args[1]), so a host-built call whose ArgNames list was shorter
        // than the member's arity escaped as a CLR IndexOutOfRangeException out of
        // every Run* entry point. The registry's descriptor table is the one
        // authority on each member's arity, and the count must match it EXACTLY:
        // a LONGER list is rejected as well (pinned policy, mirroring the
        // host-operation signature rule in ValidateHostOperationNativeSignature),
        // because the registry-built wrappers always carry exactly the declared
        // names and a surplus name is silently ignored binding metadata no host
        // can have meant. The gate sits AFTER argument binding — the caller has
        // already read every named argument — so an unbound name still reports
        // UnknownName first, and a name that is no Math function member still
        // reaches the `default:` arm below. Both dispatch twins share this one
        // implementation, so the verdict cannot drift between them.
        // A malformed host AST can carry a null name. Preserve the switch's
        // unknown-native verdict instead of passing null to the registry map.
        if (fnName is not null
            && BuiltinRegistry.TryGetMathFunctionArity(fnName, out var arity)
            && args.Length != arity)
        {
            return new EvalError.IllegalInEval(
                $"invalid native-call signature for Math.{fnName}: expected {arity} argument name(s), got {args.Length}");
        }

        // Every math member computes Decimal128 end-to-end — no double round-trip
        // in KatLang. Results use Decimal128's 34-digit format; this is not a
        // correct-rounding guarantee. The transcendental members call the
        // platform Decimal128 functions directly (DEC-RC2-1: the .NET 11 RC2
        // accuracy correction superseded KatLang's endpoint and near-1
        // reformulations, K6-R3). Domain violations
        // follow IEEE: Sqrt(-1) and Ln(-1) are NaN, Ln(0) is -Infinity, and
        // non-finite inputs propagate. Transcendental results are
        // quantum-canonicalized (see CanonicalizeMathResult); the
        // quantum-transparent members (Abs/Ceil/Floor/Round/Sign) keep their
        // argument-derived quanta exactly as System.Decimal did.
        Decimal128 result;
        switch (fnName)
        {
            case "Abs": result = Decimal128.Abs(args[0]); break;
            case "Ceil": result = Decimal128.Ceiling(args[0]); break;
            case "Floor": result = Decimal128.Floor(args[0]); break;
            case "Round":
                if (!Decimal128.IsInteger(args[1]))
                    return new EvalError.IllegalInEval("digits must be an integer");
                if (args[1] < 0)
                    return new EvalError.IllegalInEval("digits must be >= 0");
                // The smallest representable quantum is 1e-6176, so rounding is the
                // identity for any larger digit count — oversized counts clamp there
                // before the host (int) narrowing.
                result = Decimal128.Round(
                    args[0],
                    ClampRoundDigits(args[1]),
                    MidpointRounding.AwayFromZero);
                break;
            case "Sign":
                // Decimal128.Sign throws on NaN; the signum of NaN propagates as NaN.
                result = Decimal128.IsNaN(args[0]) ? Decimal128.NaN : Decimal128.Sign(args[0]);
                break;
            case "Sqrt": result = CanonicalizeMathResult(Decimal128.Sqrt(args[0])); break;
            case "Exp": result = CanonicalizeMathResult(Decimal128.Exp(args[0])); break;
            case "Ln": result = CanonicalizeMathResult(Decimal128.Log(args[0])); break;
            case "Lg": result = CanonicalizeMathResult(Decimal128.Log10(args[0])); break;
            case "Sin": result = CanonicalizeMathResult(Decimal128.Sin(args[0])); break;
            case "Asin": result = CanonicalizeMathResult(Decimal128.Asin(args[0])); break;
            case "Cos": result = CanonicalizeMathResult(Decimal128.Cos(args[0])); break;
            case "Acos": result = CanonicalizeMathResult(Decimal128.Acos(args[0])); break;
            case "Tan": result = CanonicalizeMathResult(Decimal128.Tan(args[0])); break;
            case "Atan": result = CanonicalizeMathResult(Decimal128.Atan(args[0])); break;
            case "Atan2": result = CanonicalizeMathResult(Decimal128.Atan2(args[0], args[1])); break;
            case "Pow":
                // Math.Pow and the `^` operator share one implementation, so the
                // exact integer-exponent path and the zero-base rule cannot drift.
                return EvalPow(span: null, args[0], args[1]);
            case "Log": result = CanonicalizeMathResult(Decimal128.Log(args[0], args[1])); break;
            case "Random":
            case "RandomInt":
                // Direct callers also get the individual checks, then the interval
                // checks. No invalid call consumes a word of the run's stream.
                if ((RandomBoundError(fnName, args[0]) ?? RandomBoundError(fnName, args[1])) is { } invalid)
                    return invalid;
                if (args[0] >= args[1])
                    return new EvalError.IllegalInEval(fnName == "Random"
                        ? "Math.Random start must be less than end"
                        : "Math.RandomInt start must be less than end");
                if (fnName == "Random")
                {
                    if (!Decimal128.IsFinite(args[1] - args[0]))
                        return new EvalError.IllegalInEval("Math.Random range is too large");
                    result = RandomInHalfOpenRange(args[0], args[1], randomSource);
                    break;
                }
                // Uniform INTEGER-domain generation, never a scaled fraction: flooring a
                // scaled Math.Random draw biases every span that does not divide its
                // 10^34-point lattice. Bounds are confined to the exact consecutive-integer
                // domain (|bound| <= 1e34), where every candidate result is exactly
                // representable and the span is exactly countable — beyond it, uniformity
                // over "the integers in the interval" is not even well-defined in
                // Decimal128, so such bounds are rejected rather than silently biased.
                result = SampleUniformInteger(args[0], args[1], randomSource);
                break;
            default:
                return new EvalError.IllegalInEval($"unknown native function: {fnName}");
        }

        return EvalResult<Result>.Ok(new Result.Atom(result));
    }

    internal static int ClampRoundDigits(Decimal128 digits)
        => (int)Decimal128.Min(digits, 6176);

    /// <summary>
    /// Invokes a SYNCHRONOUS host operation at its wrapper-body evaluation site. Runs
    /// inside the wrapper call's already-charged invocation region, exactly like a Math
    /// native, so no additional budget accounting applies here. Host exceptions
    /// propagate unchanged — host code failing is a host outcome, never a KatLang
    /// diagnostic (the same contract as the zero-argument property cache seam).
    /// </summary>
    private static EvalResult<Result> InvokeSynchronousHostOperation(
        HostOperation hostOperation,
        IReadOnlyList<string> argNames,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        // Every entry point routes asynchronous configurations away from the
        // synchronous evaluator; reaching one here means a routing guard was bypassed.
        // Fail loud instead of blocking on the awaitable or silently skipping the call.
        if (hostOperation.SynchronousImplementation is not { } implementation)
        {
            throw new InvalidOperationException(
                $"Asynchronous host operation '{hostOperation.Name}' reached the synchronous evaluator; " +
                "async host configurations must route through the async evaluation path.");
        }

        if (ValidateHostOperationNativeSignature(hostOperation, argNames) is { } signatureError)
            return signatureError;

        if (TryInvokeMetaReceiver(hostOperation, argNames, ctx) is { } metaReceived)
            return metaReceived;

        var argumentsR = CollectHostOperationArguments(argNames, ctx, valEnv);
        if (argumentsR.IsError) return argumentsR.Error;

        // An asynchronous twin run carries the operation's exception by value (see the helper).
        if (ctx.Budget.CarriesHostTermination)
            return InvokeSynchronousHostOperationCarryingTermination(
                hostOperation, implementation, argumentsR.Value, ctx.Budget, ctx.Observations?.StructuralTraversal);

        var value = implementation(argumentsR.Value, ctx.Budget.CancellationToken);
        return NormalizeHostOperationValue(hostOperation, value, ctx.Budget, ctx.Observations?.StructuralTraversal);
    }

    /// <summary>
    /// The invocation of <see cref="InvokeSynchronousHostOperation"/> and its async twin INSIDE AN
    /// ASYNCHRONOUS TWIN RUN'S HOST-TERMINATION BOUNDARY
    /// (<see cref="Evaluation.EvaluationBudget.CarriesHostTermination"/>): the same call and the same
    /// value boundary, but whatever the host code throws — and the fail-loud contract violation of
    /// a null return — is retained by the run as its outcome, the original exception object, and
    /// the run's marker is returned instead of a throw through every twin frame above. The run's
    /// entry point rethrows the retained exception, so the host observes exactly the exception
    /// that would have propagated. Shared by both families: neither twin body knows the transport.
    /// Out of line, and handed the run's budget rather than the by-value context: the synchronous
    /// route never takes it, and its host-call frame stays as it was.
    /// </summary>
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static EvalResult<Result> InvokeSynchronousHostOperationCarryingTermination(
        HostOperation hostOperation,
        Func<IReadOnlyList<Result>, CancellationToken, Result> implementation,
        IReadOnlyList<Result> arguments,
        Evaluation.EvaluationBudget budget,
        ValueTraversalObservations? observations)
    {
        try
        {
            var value = FoldTrampoline.InvokeHost(implementation, arguments, budget.CancellationToken);
            return NormalizeHostOperationValue(hostOperation, value, budget, observations);
        }
        catch (Exception error) when (budget.CarriesHostTermination)
        {
            return budget.RetainHostTermination(error);
        }
    }

    /// <summary>
    /// The canonical-value boundary for one SUCCESSFUL host-operation return, shared by
    /// the synchronous dispatch (<see cref="InvokeSynchronousHostOperation"/>) and the
    /// async twin's await site (<c>EvalAsynchronousHostOperationCountedAsync</c>) so the
    /// two paths cannot drift. Host code builds values with the public constructors and
    /// may hand back representations ordinary KatLang evaluation would have normalized
    /// during construction — a singleton transparent sequence around an atom, redundant
    /// nested unary sequence structure around the empty sequence — and such raw shapes
    /// diverge from equal program-produced values at representation-sensitive rules
    /// (structural equality, visible-empty counting). <see cref="Result.Normalize"/> is
    /// the ONE existing normalization algorithm and is applied here, at the host
    /// boundary, before the value reaches ANY consumer: the wrapper body's evaluation
    /// result is derived from this normalized value, so the zero-argument property cache
    /// (which stores that evaluation outcome) can only ever store the canonical value —
    /// a cache hit re-serves it without re-normalizing. Normalize is sharing-preserving
    /// and returns an already-canonical value AS ITSELF (same reference), so canonical
    /// host returns are untouched; lists and strings keep their exact opacity. Successful
    /// values only: host exceptions, faulted awaitables, and cancellation propagate
    /// before this helper runs, and a null return remains the fail-loud host contract
    /// violation.
    ///
    /// <para>The same walk ADMITS the value (SEC-01-FU, <see cref="Result.AdmitHostOperationValue"/>):
    /// every distinct nested collection's immediate count and every string's length must fit the
    /// run's effective per-collection and per-string limits, nested structures charge structural
    /// work and observe cancellation, and a refusal is the run's terminal resource error — the
    /// wrapper body fails with it, so no consumer and no cache ever receives the value.</para>
    /// </summary>
    private static EvalResult<Result> NormalizeHostOperationValue(
        HostOperation hostOperation,
        Result? value,
        Evaluation.EvaluationBudget budget,
        ValueTraversalObservations? observations)
        => value is null
            ? throw new InvalidOperationException(
                $"Host operation '{hostOperation.Name}' returned null; host operations must return a KatLang value.")
            // The same DAG-safe walk normalizes, admits, and refuses reference leaves, including
            // nested ones. No preliminary traversal of large host values is needed.
            : value.AdmitHostOperationValue(hostOperation.Name, budget, observations);

    /// <summary>
    /// A host operation may be reached only through the synthetic wrapper built by its
    /// matching <see cref="HostOperations"/> set. <see cref="Expr.NativeCall"/> remains
    /// publicly host-constructible for Math compatibility, so reject forged host calls
    /// whose environment-binding metadata does not exactly match the registered
    /// signature instead of invoking host code with an unexpected argument list.
    /// </summary>
    private static EvalError? ValidateHostOperationNativeSignature(
        HostOperation hostOperation,
        IReadOnlyList<string> argNames)
    {
        // The synthesized runtime wrapper stores the operation's immutable parameter
        // list directly, so every ordinary call takes this allocation-free O(1) path.
        // The element comparison is only for host-constructed ASTs.
        if (ReferenceEquals(argNames, hostOperation.ParameterNames))
            return null;

        if (argNames.Count == hostOperation.ParameterNames.Count)
        {
            var matches = true;
            for (var i = 0; i < argNames.Count; i++)
            {
                if (!string.Equals(argNames[i], hostOperation.ParameterNames[i], StringComparison.Ordinal))
                {
                    matches = false;
                    break;
                }
            }

            if (matches)
                return null;
        }

        return new EvalError.IllegalInEval(
            $"invalid native-call signature for host operation: {hostOperation.Name}");
    }

    /// <summary>
    /// Collects a host operation's evaluated argument values from the wrapper's bound
    /// parameter environments, in declaration order, as the read-only snapshot handed
    /// to host code. Lookup is the shared counted-first native-argument rule
    /// (<see cref="LookupNativeArgument"/>), so a callback invocation hands the
    /// host its callback-bound arguments — never a same-named ambient value. Unlike
    /// Math natives there is no numeric coercion. Each whole KatLang value must
    /// pass the host boundary before the wrapper demands the next parameter.
    /// </summary>
    private static EvalResult<IReadOnlyList<Result>> CollectHostOperationArguments(
        IReadOnlyList<string> argNames,
        EvalCtx ctx,
        ValEnv valEnv)
    {
        if (argNames.Count == 0)
            return EvalResult<IReadOnlyList<Result>>.Ok([]);

        var arguments = new Result[argNames.Count];
        for (var i = 0; i < argNames.Count; i++)
        {
            var valueR = LookupNativeArgument(ctx, valEnv, argNames[i]);
            if (valueR.IsError) return valueR.Error;
            // A HOST OPERATION RECEIVES CONCRETE VALUES (issue #204): its argument is materialized
            // here, where it is demanded, in argument order — host code never sees a list
            // evaluated on demand.
            valueR = MaterializeRunOutput(valueR, ctx);
            if (valueR.IsError) return valueR.Error;
            // A call reference never reaches host code (CallReference S1, J4); the scan is charged
            // structural work because it repeats for every host call (SEC-01-FU).
            if (HostArgumentBoundaryError(valueR.Value, ctx.Budget, ctx.Observations?.StructuralTraversal) is { } refused) return refused;
            arguments[i] = valueR.Value;
        }

        return EvalResult<IReadOnlyList<Result>>.Ok(SafeReadOnlyCollection.Over(arguments));
    }

    /// <summary>
    /// IEEE 754 <c>reduce</c> for transcendental math-function results: returns the
    /// same VALUE represented by its cohort member with the fewest trailing zeros.
    /// .NET's Decimal128 transcendentals report results at the maximum-precision
    /// quantum, which is informative only while all 34 digits are significant — an
    /// inexact result like <c>Sin(1)</c> passes through unchanged, while a
    /// mathematically exact result like <c>Lg(1000)</c> drops the uninformative
    /// trailing zeros (<c>3</c>, not <c>3.000…000</c>), matching what the previous
    /// runtime displayed. Presentation never re-rounds: this canonicalization is
    /// value-preserving and belongs to the operation, not the formatter. It is
    /// deliberately NOT applied to ordinary arithmetic or the quantum-transparent
    /// math members (Abs/Ceil/Floor/Round/Sign), whose argument-derived quanta are
    /// established KatLang display behavior.
    /// </summary>
    internal static Decimal128 CanonicalizeMathResult(Decimal128 value)
    {
        if (!Decimal128.IsFinite(value))
            return value;
        if (value == Decimal128.Zero)
            return Decimal128.IsNegative(value) ? Decimal128.NegativeZero : Decimal128.Zero;

        while (true)
        {
            var quantumExponent = Decimal128.ILogB(Decimal128.GetQuantum(value));
            var coarser = Decimal128.Quantize(value, Decimal128.ScaleB(Decimal128.One, quantumExponent + 1));
            // Coarsening only proceeds while it is exact: a changed value means a
            // significant digit would be lost, so the previous form is canonical.
            if (coarser != value || Decimal128.HaveSameQuantum(coarser, value))
                return value;

            value = coarser;
        }
    }

    /// <summary>Exact scale factor 1e-34 for composing full-precision random fractions.</summary>
    private static readonly Decimal128 RandomUnitFractionScale = Decimal128.ScaleB(Decimal128.One, -34);

    /// <summary>Exclusive bound of each independent 17-digit component draw.</summary>
    private const long RandomDecimalComponentBound = 100_000_000_000_000_000; // 1e17

    /// <summary>
    /// A uniform random fraction in [0, 1) carrying Decimal128's full 34 significant
    /// digits: two independent 17-digit draws compose one uniform integer in
    /// [0, 1e34), scaled exactly by 1e-34. Every arithmetic step is exact, and the
    /// 1e34 lattice points carry just under 113 bits of entropy —
    /// <c>Random.NextDouble</c> would cap randomness at double's 53 bits.
    /// The HIGH component is always drawn before the LOW one, each through the
    /// source's exact bounded draw (<see cref="RandomSource.NextInt64Below"/>), so
    /// under a seed the fraction is reproducible; the source is a parameter at this
    /// helper boundary so endpoint and composition behavior can be tested
    /// deterministically by scripting the bounded seam, without replacing production
    /// randomness or introducing mutable global test state. Sampling is independent
    /// of where the source's words come from: this composition is unchanged by seeding.
    /// </summary>
    internal static Decimal128 SampleRandomUnitFraction(RandomSource source)
    {
        ArgumentNullException.ThrowIfNull(source);
        var high = source.NextInt64Below(RandomDecimalComponentBound);
        var low = source.NextInt64Below(RandomDecimalComponentBound);
        if ((ulong)high >= (ulong)RandomDecimalComponentBound
            || (ulong)low >= (ulong)RandomDecimalComponentBound)
        {
            throw new InvalidOperationException(
                "The Math.Random component source returned a value outside its requested half-open bound.");
        }

        return (((Decimal128)high * RandomDecimalComponentBound) + low) * RandomUnitFractionScale;
    }

    private static Decimal128 RandomInHalfOpenRange(Decimal128 start, Decimal128 end, RandomSource source)
        => ScaleRandomUnitFractionToHalfOpenRange(start, end, SampleRandomUnitFraction(source));

    internal static Decimal128 ScaleRandomUnitFractionToHalfOpenRange(
        Decimal128 start,
        Decimal128 end,
        Decimal128 unitFraction)
    {
        var result = start + (unitFraction * (end - start));
        return result >= end ? start : result;
    }

    /// <summary>
    /// Uniform integer draw for <c>Math.RandomInt</c> over <c>[start, end)</c>:
    /// exact Int128 span plus modulo-REJECTION sampling over uniform 128-bit
    /// draws, so no span carries modulo bias and every integer in the interval is
    /// reachable with equal probability. Callers validate that both bounds are
    /// integers within ±1e34 (the exact consecutive-integer domain), so the span
    /// (at most 2e34) fits Int128 with room to spare and the chosen integer
    /// converts back to Decimal128 exactly.
    ///
    /// <para>The 128-bit draws come from the run's <see cref="RandomSource.NextUInt128"/>
    /// (two raw words, high half first), so tests can drive the mapping and rejection
    /// logic deterministically by scripting that seam. Draws at or above the largest
    /// multiple of the span below 2^128 are redrawn — the acceptance probability
    /// always exceeds one half, and each draw is independent, so the loop
    /// terminates with probability one and never biases the accepted values. Even a
    /// unit span consumes one 128-bit draw: consumption is part of the seeded-stream
    /// contract, and this sampler is unchanged by seeding.</para>
    /// </summary>
    internal static Decimal128 SampleUniformInteger(Decimal128 start, Decimal128 end, RandomSource source)
    {
        ArgumentNullException.ThrowIfNull(source);
        var startInteger = (Int128)start;
        var span = (UInt128)((Int128)end - startInteger);

        // 2^128 mod span, computed without representing 2^128: the count of
        // rejected top draws. Zero means the span divides 2^128 exactly and no
        // draw is ever rejected.
        var rejectedDrawCount = (UInt128.MaxValue % span) + 1;
        if (rejectedDrawCount == span)
            rejectedDrawCount = 0;

        UInt128 draw;
        do
        {
            draw = source.NextUInt128();
        }
        while (rejectedDrawCount != 0 && draw > UInt128.MaxValue - rejectedDrawCount);

        return (Decimal128)(startInteger + (Int128)(draw % span));
    }
}
