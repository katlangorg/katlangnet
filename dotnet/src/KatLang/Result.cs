using System.Numerics;
using System.Runtime.CompilerServices;

namespace KatLang;

/// <summary>
/// Structured evaluation result — the KatLang value model hosts read and build.
/// Corresponds to <c>Result</c> in the Lean specification.
///
/// <para><b>For hosts.</b> Values arrive as <see cref="RunResult.Success.Value"/>, as
/// direct <see cref="Evaluator"/> results, and as host-operation arguments; a host operation
/// returns one built with the variant constructors. Read a value by switching over its six
/// variants (<see cref="Atom"/>, <see cref="Str"/>, <see cref="Bool"/>,
/// <see cref="SequenceValue"/>, <see cref="ListValue"/>, and the run-internal
/// <see cref="CallReference"/>, which no host ever receives) or through the views
/// <see cref="AsNum"/> and <see cref="AsBool"/>; compare values with
/// <see cref="ValueComparer"/>, KatLang's structural equality — C# record equality compares
/// the item lists of sequence and list values by reference. <see cref="object.ToString"/> is
/// debug output, not a display or serialization format: render with
/// <see cref="RunResult.ToDisplayString"/> or a <see cref="Formatting.OutputFormatter"/>.</para>
///
/// <para>Value NESTING DEPTH is unbounded: evaluation limits bound only
/// per-collection breadth, an in-budget loop builds a depth-n value in n
/// steps, and host-constructed trees are not bounded by the parser at all.
/// Every whole-value traversal over <see cref="Result"/> trees must therefore
/// use an explicit stack instead of native recursion — a recursive walk
/// overflows the host stack on legally built deep values, and
/// <see cref="StackOverflowException"/> terminates the embedding process
/// uncatchably. The traversal stack must hold indexed continuation frames
/// (one frame per open structure level: the collection plus the next child
/// index), NEVER one entry per pending sibling — a legal collection holds up
/// to 100,000 items, so sibling-granular stacks scale with breadth and
/// allocate large-object-heap-sized backing arrays for wide, shallow values.
/// Auxiliary traversal storage is O(nesting depth); storage for a produced
/// value, atom collection, string, or AST is required output, not traversal
/// overhead. Display rendering follows the same no-recursion rule
/// (<c>KatLangEngine.AppendValue</c>).</para>
///
/// <para>A value is also a DAG, not a tree: an immutable child may be shared by
/// many parents (<c>W = [x, x]</c> applied n times reaches n+1 distinct nodes
/// through 2^n root-to-leaf paths), so a walk whose work is proportional to
/// PATHS is exponential on legally built values. Every walk a shared node can
/// blow up therefore memoizes by REFERENCE IDENTITY for the duration of ONE
/// top-level operation: structural equality — the context-free
/// <see cref="ValueComparer"/> and the evaluator's charged walks
/// (<see cref="EvaluatorValueEquals"/> and the SEC-02 operation comparer) alike —
/// keeps EQUAL knowledge as equivalence classes of references
/// (<see cref="ReferenceClasses"/>, union–find), so a pair whose two references
/// are already known equal through any chain is skipped, and two equal values
/// whose internal sharing differs (no node-to-node correspondence) cost
/// O(|A| + |B|) instead of |A|·|B| reference pairs;
/// structural hashing computes each node's hash at most once, the
/// <see cref="Normalize"/> rebuild computes each node's normal form at most
/// once, and the bounded atom collectors
/// (<see cref="TryLanguageAtoms"/>, <see cref="TryToHostAtoms"/>) descend each
/// nested structure node at most once: a completed descent records the node's
/// run of atoms (where it starts in the output and how long it is), and every
/// later shared occurrence REPLAYS that run from the output instead of
/// re-descending (an atomless node's empty run is simply skipped). The
/// collectors' atom OUTPUT stays per-path by contract, bounded by their
/// <c>maxItems</c> parameter (a replay that would pass it appends exactly the
/// prefix the per-path walk would have); their WORK is per distinct nested
/// node plus the output, so neither an atomLESS shared subgraph — which that
/// bound can never stop — nor a wide atom-bearing one reached through many
/// paths is re-walked per path. Each memo is the one deliberate exception to
/// the O(nesting depth) rule above: it is O(distinct nodes actually reached)
/// — O(distinct pairs reached) only for the operation comparer's retained
/// unequal/string verdicts — never
/// O(paths), and it is allocated lazily so flat values still
/// allocate none. Memo state belongs to one call and is discarded with it; no
/// hash, comparison result, normal form, or atom run is ever cached on a
/// <see cref="Result"/>. The one wider lifetime is an evaluator OPERATION
/// comparer (SEC-02, <c>CreateOperationComparer</c>): one <c>contains</c> or
/// <c>distinct</c> evaluation shares one equality/hash memo across all its
/// items, keeps only completed knowledge and hashes, charges its walks to the
/// run's budget, and drops the memo when the builtin returns. The atom
/// collectors charge nothing but observe host cancellation once per
/// <see cref="ValueSemanticComparer.UnitsPerCharge"/> slot reads and replayed
/// atoms.</para>
///
/// <para>A value-PRODUCING walk must also preserve sharing, or it converts a
/// compact DAG into the exponentially larger tree its paths spell out and hands
/// that tree to every later operation. <see cref="Normalize"/> therefore rebuilds
/// only what actually changes: an already-normal node normalizes to ITSELF, and
/// a shared child contributes the SAME normalized reference to each of its
/// parents.</para>
///
/// <para>A C# <c>closed</c> hierarchy, like the Lean inductive: <see cref="Atom"/>,
/// <see cref="Str"/>, <see cref="Bool"/>, <see cref="SequenceValue"/>,
/// <see cref="ListValue"/> and <see cref="CallReference"/> are its only variants, no other
/// assembly can derive from it, and a switch EXPRESSION naming all six is compiler-exhaustive
/// with no catch-all arm
/// — the value views
/// here (<see cref="ToItems"/>, <see cref="AsNum"/>) and the evaluator's
/// Lean-modeled projections are written that way, so a new variant fails the build
/// there until it is decided. Iterative statement-form walks (equality, hashing,
/// rendering) cannot be compiler-checked and keep their own defaults.</para>
/// </summary>
public closed record Result
{
    private Result() { }

    /// <summary>
    /// KatLang value-semantic comparer for <see cref="Result"/>.
    /// Atoms compare by <see cref="Decimal128.Equals(Decimal128)"/> value
    /// semantics (NaN is the same value as NaN; quantum/trailing zeros are
    /// ignored, so 1.5 and 1.50 are one value), strings by exact string value,
    /// and sequence and list values structurally by ordered child results.
    /// Different value kinds compare unequal (a list never equals a sequence).
    /// </summary>
    public static IEqualityComparer<Result> ValueComparer => SharedValueComparer;

    /// <summary><see cref="ValueComparer"/> typed as its sealed class, so internal callers bind its methods directly.</summary>
    internal static readonly ValueSemanticComparer SharedValueComparer = new(observations: null);

    /// <summary>
    /// Returns a value comparer bound to <paramref name="observations"/>: the shared observer-less
    /// <see cref="ValueComparer"/> when it is <c>null</c> (every production path), otherwise a fresh
    /// comparer that records the structural work its equality and hash walks perform. The observer
    /// is passive — it changes neither equality, hashing, memoization, nor traversal order — and
    /// belongs to one measured operation, so counts never cross operations, runs, or threads.
    /// </summary>
    internal static IEqualityComparer<Result> CreateObservedValueComparer(ValueTraversalObservations? observations)
        => observations is null ? ValueComparer : new ValueSemanticComparer(observations);

    /// <summary>
    /// Returns a fresh OPERATION comparer for one evaluator operation over many values — one
    /// <c>contains</c> or one <c>distinct</c> evaluation (SEC-02), one charged comparison, or one
    /// binder activation's repeated-name agreements (SEC-02-FU, <see cref="EvaluatorValueEquals"/>).
    /// It decides exactly the
    /// <see cref="ValueComparer"/> equality and the same hashes, but its reference-identity memos
    /// live for the whole operation instead of one top-level call: completed pair verdicts (equal
    /// AND unequal) and completed node hashes of every pair or node worth retaining (see
    /// <see cref="ValueSemanticComparer.RetainedWidth"/>) are reused by every later comparison or
    /// hash of the operation, so N references to one deep value are walked once, not N times. Its walks charge
    /// their work to <paramref name="budget"/> (<see cref="Evaluation.EvaluationBudget.TryChargeStructuralWork"/>),
    /// which also observes the run's host cancellation during a long walk. A refused charge
    /// throws <see cref="Evaluation.StructuralWorkRefusedException"/> out of the comparer; the owning
    /// operation catches it and returns its retained error. Discard the comparer with the operation:
    /// after any exception escapes a walk, the comparer refuses further use, so no incomplete memo
    /// entry is ever read.
    /// </summary>
    internal static ValueSemanticComparer CreateOperationComparer(
        Evaluation.EvaluationBudget budget, ValueTraversalObservations? observations = null)
    {
        ArgumentNullException.ThrowIfNull(budget);
        return ValueSemanticComparer.ForOperation(budget, observations);
    }

    /// <summary>
    /// ONE evaluator-owned value comparison (SEC-02-FU): <c>==</c>/<c>!=</c> and every other single
    /// language-level equality the evaluator decides. Exactly the <see cref="ValueComparer"/> verdict,
    /// but a comparison that has real structural or string work to do runs through a fresh operation
    /// comparer, so its walk charges <paramref name="budget"/> and observes the run's host cancellation
    /// exactly like <c>contains</c> and <c>distinct</c>. Every other pair — scalars, references to one
    /// value, different kinds or counts, empty structures, short strings — is decided by the
    /// context-free comparer in O(1) without allocating anything. Returns the budget's terminal
    /// refusal as an error, never as inequality; cancellation stays the budget's
    /// <see cref="OperationCanceledException"/>.
    /// </summary>
    internal static EvalResult<bool> EvaluatorValueEquals(
        Result x, Result y, Evaluation.EvaluationBudget budget, ValueTraversalObservations? observations)
    {
        // SEC-02-FU2: the scalar pairs an ordinary program compares are decided in place, with the
        // comparer's own value semantics (Decimal128.Equals: NaN is one value, quantum and the sign
        // of zero are ignored; a number never equals a Boolean), before any further dispatch; so are
        // one shared reference and a pair of strings the comparer decides in O(1).
        if (x is Atom(var leftNumber))
            return EvalResult<bool>.Ok(y is Atom(var rightNumber) && leftNumber.Equals(rightNumber));
        if (x is Bool(var leftFlag))
            return EvalResult<bool>.Ok(y is Bool(var rightFlag) && leftFlag == rightFlag);
        if (ReferenceEquals(x, y))
            return EvalResult<bool>.Ok(true);
        if (x is Str(var leftText))
        {
            if (y is not Str(var rightText))
                return EvalResult<bool>.Ok(false);
            return ValueSemanticComparer.RequiresChargedStringWalk(leftText, rightText)
                ? ValueSemanticComparer.SingleChargedEquals(x, y, budget, observations)
                : EvalResult<bool>.Ok(string.Equals(leftText, rightText, StringComparison.Ordinal));
        }

        return ValueSemanticComparer.RequiresChargedWalk(x, y)
            ? ValueSemanticComparer.SingleChargedEquals(x, y, budget, observations)
            : EvalResult<bool>.Ok(SharedValueComparer.Equals(x, y));
    }

    /// <summary>
    /// A single numeric value, backed by IEEE 754 <see cref="Decimal128"/>
    /// (34 significant decimal digits; NaN, infinities, and signed zero are
    /// representable values, not errors).
    /// </summary>
    public sealed record Atom(Decimal128 Value) : Result;

    /// <summary>A first-class string value. Lean: Result.str.</summary>
    /// <exception cref="ArgumentNullException"><paramref name="Value"/> is null.</exception>
    public sealed record Str(string Value) : Result
    {
        private readonly string _value = Value ?? throw new ArgumentNullException(nameof(Value));

        /// <summary>The string's UTF-16 content, never null.</summary>
        /// <exception cref="ArgumentNullException">Initialized with null.</exception>
        public string Value
        {
            get => _value;
            init => _value = value ?? throw new ArgumentNullException(nameof(Value));
        }
    }

    /// <summary>
    /// A first-class Boolean value, <c>true</c> or <c>false</c>. It is a scalar value kind
    /// of its own: never a number (no implicit conversion in either direction —
    /// <c>true == 1</c> is <c>false</c> and <c>true + 1</c> is an operand error), never
    /// ordered, and the ONLY kind with a truth value. Produced by the Boolean literals,
    /// every comparison operator, the logical operators, and <c>contains</c>; consumed
    /// wherever a condition or predicate is required (<c>if</c>, <c>filter</c>, the
    /// <c>while</c> continuation flag, <c>not</c>, <c>and</c>, <c>or</c>, <c>xor</c>)
    /// through <see cref="AsBool"/>. Displayed as lowercase <c>true</c> / <c>false</c>.
    /// Lean: <c>Result.bool</c>.
    /// </summary>
    public sealed record Bool(bool Value) : Result;

    /// <summary>
    /// A sequence value containing ordered child results.
    ///
    /// Sequence values are OBSERVABLY immutable, following the same model as
    /// <see cref="ListValue"/>: public construction snapshots the supplied
    /// items (mutating the constructor input afterwards cannot change the
    /// value), and <see cref="Items"/> exposes only a read-only view whose
    /// mutation members throw without changing the value. Trusted internal
    /// construction may instead transfer exclusive ownership of freshly built
    /// storage via <see cref="TakeOwnership"/>; internal mutation of sequence
    /// storage is permitted only before the value is published or under proven
    /// exclusive ownership where no previously observable value can change.
    /// Note: C# record equality is not KatLang language equality — KatLang
    /// structural equality uses <see cref="ValueComparer"/>.
    /// </summary>
    public sealed record SequenceValue : Result
    {
        private readonly IReadOnlyList<Result> items;

        /// <summary>
        /// Snapshot construction for host-facing / untrusted input: copies
        /// <paramref name="items"/>, so the caller retains no alias through
        /// which this value could later be mutated.
        /// </summary>
        /// <exception cref="ArgumentNullException"><paramref name="items"/> is null.</exception>
        /// <exception cref="ArgumentException"><paramref name="items"/> contains a null element.</exception>
        public SequenceValue(IEnumerable<Result> items)
            : this(SnapshotHostItems(items))
        {
        }

        private SequenceValue(Result[] exclusivelyOwnedItems)
            => items = SafeReadOnlyCollection.Over(exclusivelyOwnedItems);

        /// <summary>
        /// Trusted ownership-transfer construction: wraps
        /// <paramref name="exclusivelyOwnedItems"/> without copying.
        /// Invariant: after this call the storage belongs to the sequence
        /// value — the caller must never mutate, reuse, retain a mutable alias
        /// to, or expose the transferred array. Use only for storage that
        /// provably has no other owner (e.g. a freshly materialized array).
        /// </summary>
        internal static SequenceValue TakeOwnership(Result[] exclusivelyOwnedItems)
            => new(exclusivelyOwnedItems);

        /// <summary>
        /// Ordered items as a read-only view. The view never exposes the
        /// backing storage: casting it to a mutable collection interface
        /// yields an object that rejects every mutation operation, and its
        /// non-generic <see cref="System.Collections.ICollection.SyncRoot"/>
        /// is the view itself, never the storage. One view per value: record
        /// equality compares it by reference and a <c>with</c> copy shares it.
        /// Reflection and unsafe code are outside this guarantee.
        /// </summary>
        public IReadOnlyList<Result> Items => items;

        public void Deconstruct(out IReadOnlyList<Result> items) => items = this.items;
    }

    /// <summary>
    /// A list value <c>[a, b, c]</c>. Unlike sequence values,
    /// list structure is never singleton-normalized: <c>[7]</c> and <c>7</c>
    /// are distinct values, <c>[]</c> is distinct from the empty sequence
    /// value <c>()</c>, and nesting is preserved exactly.
    ///
    /// List values are OBSERVABLY immutable: public construction snapshots the
    /// supplied items (mutating the constructor input afterwards cannot change
    /// the value), and <see cref="Items"/> exposes only a read-only view whose
    /// mutation members throw without changing the value. Trusted internal
    /// construction may instead transfer exclusive ownership of freshly built
    /// storage via <see cref="TakeOwnership"/>; internal mutation of list
    /// storage is permitted only before the value is published or under proven
    /// exclusive ownership where no previously observable value can change.
    /// Note: C# record equality is not KatLang language equality — KatLang
    /// structural equality uses <see cref="ValueComparer"/>.
    /// Lean: <c>Result.listValue</c>.
    /// </summary>
    public sealed record ListValue : Result
    {
        private readonly IReadOnlyList<Result> items;
        // LAZY COLLECTIONS (issue #204, November 2026): a list whose positions are evaluated on
        // demand — a list literal with a deferred element, a `map` / `filter` / `take` result — is
        // this same variant over a run-internal position source instead of concrete items. It
        // exists only inside its run: every value a run hands out is materialized first
        // (<c>Evaluator.MaterializeRunOutput</c> and its async twin), so a host only ever sees concrete lists.
        // Lean: a <c>listValue</c> holding <c>deferred</c> items, or a <c>pendingList</c>.
        private readonly Evaluator.LazyList? lazy;

        /// <summary>
        /// Snapshot construction for host-facing / untrusted input: copies
        /// <paramref name="items"/>, so the caller retains no alias through
        /// which this value could later be mutated.
        /// </summary>
        /// <exception cref="ArgumentNullException"><paramref name="items"/> is null.</exception>
        /// <exception cref="ArgumentException"><paramref name="items"/> contains a null element.</exception>
        public ListValue(IEnumerable<Result> items)
            : this(SnapshotHostItems(items))
        {
        }

        private ListValue(Result[] exclusivelyOwnedItems)
            => items = SafeReadOnlyCollection.Over(exclusivelyOwnedItems);

        private ListValue(Evaluator.LazyList lazy)
        {
            this.lazy = lazy;
            items = [];
        }

        /// <summary>
        /// Trusted ownership-transfer construction: wraps
        /// <paramref name="exclusivelyOwnedItems"/> without copying.
        /// Invariant: after this call the storage belongs to the list value —
        /// the caller must never mutate, reuse, or expose the transferred
        /// array. Use only for storage that provably has no other owner
        /// (e.g. a freshly materialized array).
        /// </summary>
        internal static ListValue TakeOwnership(Result[] exclusivelyOwnedItems)
            => new(exclusivelyOwnedItems);

        /// <summary>
        /// A list whose positions are evaluated on demand (lazy collections, issue #204): the value
        /// of one collection INSTANCE over <paramref name="source"/>, which owns the positions'
        /// shared demand state. Run-internal: it never reaches a host.
        /// </summary>
        internal static ListValue Deferred(Evaluator.LazyList source)
            => new(source);

        /// <summary>
        /// The run-internal position source of a list evaluated on demand, or <c>null</c> for a
        /// concrete list. Every evaluator consumer reads a lazy list through it
        /// (<c>Evaluator.LazyLists.cs</c>); CLR equality, hashing and debug text never do.
        /// </summary>
        internal Evaluator.LazyList? Lazy => lazy;

        /// <summary>
        /// Ordered elements as a read-only view. The view never exposes the
        /// backing storage: casting it to a mutable collection interface
        /// yields an object that rejects every mutation operation, and its
        /// non-generic <see cref="System.Collections.ICollection.SyncRoot"/>
        /// is the view itself, never the storage. One view per value: record
        /// equality compares it by reference and a <c>with</c> copy shares it.
        /// Reflection and unsafe code are outside this guarantee.
        /// </summary>
        /// <exception cref="InvalidOperationException">
        /// Never for a value a host receives. Inside the evaluator, the list is still evaluated on
        /// demand: its elements are read through its position source, never through this view.
        /// </exception>
        public IReadOnlyList<Result> Items
            => lazy is null
                ? items
                : throw new InvalidOperationException(
                    "A list evaluated on demand has no concrete items until it is materialized.");

        public void Deconstruct(out IReadOnlyList<Result> items) => items = Items;

        // Debug text never evaluates anything: a list evaluated on demand prints no elements.
        protected override bool PrintMembers(System.Text.StringBuilder builder)
        {
            if (lazy is not null)
            {
                builder.Append("Items = <deferred>");
                return true;
            }

            builder.Append("Items = ");
            builder.Append(items);
            return true;
        }
    }

    /// <summary>
    /// A CALL REFERENCE (CallReference S1, October 2026): the opaque, run-scoped value a
    /// <c>meta</c> parameter binds — the invocation plan of ONE supplied call computation, captured
    /// without evaluating it (<c>Capture(meta operation) = operation</c>,
    /// <c>R = Capture(Square(5))</c>). Its one operation is <c>R.Invoke()</c>, which executes the
    /// captured call afresh over its original argument cells. Inside its run it is an ordinary
    /// value — properties, parameters, lists, sequences, selection and <c>if</c> carry it, and
    /// <c>==</c> compares plan identity — but it has no callable identity, no members, no number,
    /// Boolean or text view and no ordering.
    ///
    /// <para><b>For hosts.</b> A call reference never leaves its run: every evaluator and engine
    /// result, every host-operation argument and every display or formatting boundary refuses a
    /// value that contains one (a <see cref="KatLangErrorCode.TypeMismatch"/> naming the boundary),
    /// so a host never receives this variant and cannot construct one. It exists publicly only
    /// so that the closed hierarchy stays exhaustive. Lean: <c>Result.callRef</c>.</para>
    ///
    /// <para><b>Argument views (CallReference S2).</b> The same variant also carries a reference's
    /// ARGUMENT VIEW, <c>R.Arguments</c> (an internal facet, <see cref="IsArgumentView"/>; Lean
    /// <c>Result.argView</c>): the lazy, read-only view of the captured call's ORIGINAL effective
    /// argument cells. A view and its reference are different values (<c>R == R.Arguments</c> is
    /// false), a view is never invocable, and it obeys every boundary above. <c>count</c> reads its
    /// cardinality. Selection and <c>first</c>/<c>last</c> read individual positions.
    /// Assignment deconstruction binds those positions lazily. The argument spread
    /// <c>F(R.Arguments*)</c> transports the original cells.</para>
    /// </summary>
    public sealed record CallReference : Result
    {
        private CallReference? _argumentView;

        internal CallReference(Evaluator.InvocationPlan plan) => Plan = plan;

        private CallReference(Evaluator.InvocationPlan plan, bool isArgumentView)
        {
            Plan = plan;
            IsArgumentView = isArgumentView;
        }

        /// <summary>The plan this reference denotes: its identity (one reference per plan).</summary>
        internal Evaluator.InvocationPlan Plan { get; }

        /// <summary>
        /// Whether this value is the plan's ARGUMENT VIEW (<c>R.Arguments</c>, CallReference S2) rather
        /// than the reference itself. Lean: <c>Result.argView</c> versus <c>Result.callRef</c>.
        /// </summary>
        internal bool IsArgumentView { get; }

        /// <summary>
        /// The reference's one argument view, allocated on the first <c>R.Arguments</c>: every read
        /// returns this same object, so the view has a stable identity. Obtaining it reads nothing.
        /// Lean: <c>argumentsOfValue</c>.
        /// </summary>
        internal CallReference ArgumentView
            => IsArgumentView
                ? throw new InvalidOperationException("An argument view has no argument view.")
                : Volatile.Read(ref _argumentView)
                    ?? Interlocked.CompareExchange(ref _argumentView, new CallReference(Plan, isArgumentView: true), null)
                    ?? _argumentView!;

        /// <summary>The owning run's budget: the reference's run identity.</summary>
        internal Evaluation.EvaluationBudget Budget => Plan.Caller.Budget;

        /// <summary>
        /// Executes the target afresh over the plan's prepared argument cells (internal seam; the
        /// language route is <c>R.Invoke()</c>, which adds the run-ownership checks).
        /// Lean: <c>NeedPlan.invoke</c>.
        /// </summary>
        internal EvalResult<Evaluator.CountedResult> Invoke() => Evaluator.InvokePlan(Plan);

        /// <summary>The async twin of <see cref="Invoke"/>.</summary>
        internal ValueTask<EvalResult<Evaluator.CountedResult>> InvokeAsync() => Evaluator.InvokePlanAsync(Plan);

        /// <summary>
        /// Record equality is plan identity and facet only — never the lazily cached view handle, so
        /// reading <c>R.Arguments</c> changes neither equality nor the hash of <c>R</c>.
        /// </summary>
        public bool Equals(CallReference? other)
            => ReferenceEquals(this, other)
                || other is not null && ReferenceEquals(Plan, other.Plan) && IsArgumentView == other.IsArgumentView;

        /// <inheritdoc />
        public override int GetHashCode()
            => HashCode.Combine(System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(Plan), IsArgumentView);

        // No public state: the record's debug text is `CallReference { }` and never shows the plan,
        // its cells or its context.
    }

    /// <summary>
    /// The snapshot behind the public collection constructors: one copy of the caller's items,
    /// rejecting a null collection or a null element at the construction site — a value that
    /// held one would otherwise fail far from the host code that built it, inside evaluation
    /// or rendering.
    /// </summary>
    private static Result[] SnapshotHostItems(IEnumerable<Result> items)
    {
        ArgumentNullException.ThrowIfNull(items);
        var snapshot = SafeReadOnlyCollection.CopyHostInput(items);
        foreach (var item in snapshot)
        {
            if (item is null)
                throw new ArgumentException("A KatLang value cannot contain a null item.", nameof(items));
        }

        return snapshot;
    }

    /// <summary>
    /// Normalize: unwrap single-element sequence values recursively. Lists are
    /// exact: their elements normalize (redundant SEQUENCE structure inside a
    /// list still normalizes) but the list boundary itself never collapses.
    /// Lean: Result.normalize
    /// </summary>
    internal Result Normalize()
    {
        var none = default(HostValueAdmission);
        return NormalizeCore(observations: null, ref none, out _)!;
    }

    /// <summary>
    /// HOST-VALUE ADMISSION (SEC-01-FU, October 2026): the ONE boundary a successful host-operation
    /// return crosses before any consumer, cache, or later evaluation sees it. Host code built the
    /// value outside every evaluator reservation, so the SAME DAG-safe walk that normalizes it also
    /// admits it — no second traversal:
    /// <list type="bullet">
    ///   <item>every distinct sequence or list node's IMMEDIATE item count is checked against the
    ///   run's effective <see cref="EvaluationLimits.MaxCollectionItems"/> BEFORE its children are
    ///   visited or any rebuilt storage is allocated (a nested value occupies one parent slot);</item>
    ///   <item>every string leaf is checked against the effective
    ///   <see cref="EvaluationLimits.MaxStringLength"/>;</item>
    ///   <item>a call-reference leaf stays the fail-loud host contract violation it was;</item>
    ///   <item>nested structures charge structural work (the SEC-02 unit: one per slot inspected
    ///   inside a nested structure and one per nested structure completed; the top-level value's own
    ///   slots are bounded by its admitted count and charge nothing), counted per scan segment and
    ///   flushed through <see cref="Evaluation.EvaluationBudget.TryChargeStructuralWork"/> — which also
    ///   observes host cancellation — whenever at least <see cref="ValueSemanticComparer.UnitsPerCharge"/>
    ///   are pending, and at completion. A segment is at most one admitted node's slots, so
    ///   cancellation latency stays bounded by the per-collection limit.</item>
    /// </list>
    /// A refusal is the terminal resource error the budget retained; the value is neither returned
    /// nor cached. Admission is a size check, NOT a reservation: the cumulative materialization
    /// counters record what evaluation CONSTRUCTS, and the host, not the run, constructed this value
    /// (a host may return an argument, a value it keeps, or one shared across calls and runs).
    /// </summary>
    internal EvalResult<Result> AdmitHostOperationValue(
        string operationName,
        Evaluation.EvaluationBudget budget,
        ValueTraversalObservations? observations)
    {
        var admission = new HostValueAdmission(operationName, budget, observations);
        var normalized = NormalizeCore(observations, ref admission, out var refusal);
        return refusal is null ? EvalResult<Result>.Ok(normalized!) : refusal;
    }

    /// <summary>
    /// <see cref="Normalize"/> with a passive observer recording the structural work the walk
    /// performs. The observer changes neither the normalized value, the memoization, nor the
    /// traversal order, and belongs to one measured operation, so counts never cross operations,
    /// runs, or threads. Used only by the shared-value-graph complexity regressions.
    /// </summary>
    internal Result NormalizeObserved(ValueTraversalObservations observations)
    {
        var none = default(HostValueAdmission);
        return NormalizeCore(observations, ref none, out _)!;
    }

    /// <summary>
    /// Post-order rebuild with explicit frames (see the depth note on the class) and a
    /// REFERENCE-IDENTITY memo (see the DAG note): normalization is a pure function of the node —
    /// a sequence collapses when it holds exactly one normalized child and a list never collapses,
    /// both decided from the node's own kind and its children's normal forms, with no parent,
    /// position, or accumulator context — so one node's normal form is computed once per top-level
    /// call and reused at every shared occurrence.
    ///
    /// <para>A frame allocates its destination array only when some child's normal form differs
    /// from the written child, so an already-normal node normalizes to ITSELF: no replacement
    /// value or child storage is allocated for it, and the input's sharing survives into the
    /// output unchanged. Termination relies on the acyclicity every constructible value has (a
    /// node is completed and memoized before any parent can reach it again); an ownership-violating
    /// aliased graph is not a supported value and has no normal form to produce.</para>
    ///
    /// <para>With an ACTIVE <paramref name="admission"/> (host returns only,
    /// <see cref="AdmitHostOperationValue"/>) a node's count is checked when its frame is created,
    /// before any child is visited, so the first violation in depth-first, left-to-right order stops
    /// the walk: <paramref name="refusal"/> is set and <c>null</c> returned.</para>
    /// </summary>
    private Result? NormalizeCore(
        ValueTraversalObservations? observations,
        ref HostValueAdmission admission,
        out EvalError? refusal)
    {
        refusal = null;
        if (this is not (SequenceValue or ListValue))
        {
            if (admission.IsActive)
                refusal = admission.AdmitLeaf(this);
            return refusal is null ? this : null;
        }

        var root = new NormalizeFrame(this);
        if (admission.IsActive && (refusal = admission.AdmitStructure(root.Count)) is not null)
            return null;

        var frames = new Stack<NormalizeFrame>();
        // One entry per distinct nested structure node reached, for the duration of THIS call
        // only; allocated on the first nested descent, so flat values allocate none.
        Dictionary<Result, Result>? memo = null;
        frames.Push(root);
        observations?.RecordNormalizeStructureExpansion();

        while (true)
        {
            var frame = frames.Peek();
            // Admission charges only the slots of NESTED structures, counted per scan segment
            // (every slot this pass inspects, the one it descends into included) rather than per
            // slot; a segment is at most one admitted node's slots.
            var charged = admission.IsActive && frames.Count > 1;
            var segmentStart = frame.Next;
            var descend = false;

            while (frame.Next < frame.Count)
            {
                var child = frame.Source[frame.Next];
                if (child is not (SequenceValue or ListValue))
                {
                    // Numbers and Booleans are fixed-size: only strings and references need admission.
                    if (child is Str or CallReference && admission.IsActive && (refusal = admission.AdmitLeaf(child)) is not null)
                        return null;
                    // A leaf is its own normal form.
                    frame.Accept(child);
                }
                else if (memo is not null && memo.TryGetValue(child, out var normalizedChild))
                {
                    frame.Accept(normalizedChild);
                }
                else
                {
                    descend = true;
                    break;
                }
            }

            if (charged && (refusal = admission.Charge(frame.Next - segmentStart + (descend ? 1 : 0))) is not null)
                return null;

            if (descend)
            {
                var nested = new NormalizeFrame(frame.Source[frame.Next]);
                if (admission.IsActive && (refusal = admission.AdmitStructure(nested.Count)) is not null)
                    return null;
                memo ??= new Dictionary<Result, Result>(ReferenceEqualityComparer.Instance);
                frames.Push(nested);
                observations?.RecordNormalizeStructureExpansion();
                continue;
            }

            var normalized = frame.Complete();
            frames.Pop();
            if (frames.Count == 0)
            {
                if (admission.IsActive && (refusal = admission.Flush()) is not null)
                    return null;
                return normalized;
            }

            // A nested structure's completion is one admission unit.
            if (charged && (refusal = admission.Charge(1)) is not null)
                return null;

            // Every non-root frame was pushed through the descent above, which allocates the memo.
            memo![frame.Node] = normalized;
            frames.Peek().Accept(normalized);
        }
    }

    /// <summary>
    /// The state of ONE host-value admission walk (<see cref="AdmitHostOperationValue"/>), held by
    /// reference on the walk's own stack frame (no allocation): the limits come from the run's
    /// budget, and pending structural-work units are flushed to it in blocks. The default value is
    /// INACTIVE — ordinary normalization admits nothing. Never shared, so no count crosses returns,
    /// runs, or threads.
    /// </summary>
    private struct HostValueAdmission(
        string operationName,
        Evaluation.EvaluationBudget budget,
        ValueTraversalObservations? observations)
    {
        private readonly string operationName = operationName;
        private readonly Evaluation.EvaluationBudget? budget = budget;
        private readonly ValueTraversalObservations? observations = observations;
        private int pendingUnits;

        public readonly bool IsActive => budget is not null;

        /// <summary>A leaf: a call reference is the host contract violation; a string is length-checked.</summary>
        public readonly EvalError? AdmitLeaf(Result leaf)
        {
            if (leaf is CallReference)
                throw new InvalidOperationException(
                    $"Host operation '{operationName}' returned a call reference; call references never leave their run.");
            return leaf is Str(var text) ? budget!.TryAdmitHostString(text.Length) : null;
        }

        /// <summary>A structure node's immediate item count, checked before any of its children.</summary>
        public readonly EvalError? AdmitStructure(int count) => budget!.TryAdmitHostCollection(count);

        /// <summary>
        /// Counts <paramref name="units"/> and charges the pending units once they reach
        /// <see cref="ValueSemanticComparer.UnitsPerCharge"/>.
        /// </summary>
        public EvalError? Charge(int units)
            => (pendingUnits += units) < ValueSemanticComparer.UnitsPerCharge ? null : Flush();

        /// <summary>Charges the pending units, observing host cancellation, when there are any.</summary>
        public EvalError? Flush()
        {
            var units = pendingUnits;
            if (units == 0)
                return null;
            pendingUnits = 0;
            observations?.RecordStructuralWorkCharge(units);
            return budget!.TryChargeStructuralWork(units);
        }
    }

    /// <summary>One in-progress structure rebuild in the <see cref="NormalizeCore"/> walk.</summary>
    private sealed class NormalizeFrame
    {
        public readonly Result Node;
        public readonly IReadOnlyList<Result> Source;
        public readonly bool IsSequence;
        public int Next;

        /// <summary>
        /// Destination storage, allocated only once a child's normal form differs from the written
        /// child. While it is <c>null</c> every accepted child so far IS the written child, so the
        /// node is its own normal form and no new structure is built.
        /// </summary>
        private Result[]? rebuilt;

        public NormalizeFrame(Result structure)
        {
            Node = structure;
            switch (structure)
            {
                case SequenceValue(var items):
                    Source = items;
                    IsSequence = true;
                    break;
                case ListValue(var items):
                    Source = items;
                    IsSequence = false;
                    break;
                default:
                    throw new ArgumentException(
                        "Normalize frames require a sequence or list value.", nameof(structure));
            }
        }

        public int Count => Source.Count;

        /// <summary>Fills the open slot with that child's normal form.</summary>
        public void Accept(Result normalizedChild)
        {
            if (rebuilt is null)
            {
                if (ReferenceEquals(normalizedChild, Source[Next]))
                {
                    Next++;
                    return;
                }

                rebuilt = new Result[Source.Count];
                for (var i = 0; i < Next; i++)
                    rebuilt[i] = Source[i];
            }

            rebuilt[Next++] = normalizedChild;
        }

        public Result Complete()
        {
            if (IsSequence && Source.Count == 1)
                return rebuilt is null ? Source[0] : rebuilt[0];
            if (rebuilt is null)
                return Node;
            return IsSequence
                ? SequenceValue.TakeOwnership(rebuilt)
                : ListValue.TakeOwnership(rebuilt);
        }
    }

    /// <summary>
    /// Language-level atom collection for the <c>atoms</c> builtin:
    /// recursively collect numeric atoms depth-first, left-to-right, through
    /// BOTH sequence and exact list boundaries. Strings, Boolean values, and
    /// any other non-numeric leaves contribute no atoms. The builtin
    /// materializes this collection as ONE list value.
    /// Deliberately separate from <see cref="ToHostAtoms"/> (host projection
    /// returns host numbers), so the two contracts cannot drift through
    /// shared code. Neither is a truth view: only <see cref="AsBool"/> decides
    /// a condition.
    /// Lean: <c>Result.languageAtoms</c>.
    /// </summary>
    internal IReadOnlyList<Decimal128> LanguageAtoms()
    {
        _ = TryLanguageAtoms(long.MaxValue, out var collected);
        return collected;
    }

    /// <summary>
    /// Bounded form of <see cref="LanguageAtoms"/>: stops collecting as soon as more than
    /// <paramref name="maxItems"/> atoms have been found and returns <c>false</c>.
    ///
    /// <para>Atom collection is the one collection producer whose output can be far larger
    /// than its input — nesting a value inside itself repeatedly (<c>[A, A]</c>) doubles the
    /// atom count per level while adding only two item slots — so its result cannot be
    /// bounded by counting the input. Stopping the traversal early keeps the intermediate
    /// list bounded too, which a count-first prepass would not. The atom bound alone cannot
    /// bound the WORK: re-descending a shared structure re-reads every slot below it while
    /// adding only its atoms, and an atomless one adds none, so a per-occurrence walk is
    /// O(paths × width) whatever the bound. Every completed nested structure's run of atoms
    /// is therefore memoized and REPLAYED at its later shared occurrences (see the DAG note
    /// on the class): each distinct nested structure's slots are read once, and everything
    /// else the walk does is copying the atoms it outputs.</para>
    ///
    /// <para>A non-null <paramref name="budget"/> (the <c>atoms</c> builtin passes its run's)
    /// is observed for host cancellation once per
    /// <see cref="ValueSemanticComparer.UnitsPerCharge"/> units of work — slot reads plus
    /// replayed atoms — without charging any step, item, or structural-work counter.</para>
    /// </summary>
    internal bool TryLanguageAtoms(
        long maxItems, out IReadOnlyList<Decimal128> atoms, Evaluation.EvaluationBudget? budget = null)
        => TryLanguageAtomsObserved(maxItems, observations: null, out atoms, budget);

    /// <summary>
    /// The bounded language walk, with an optional observer of its slot visits, replays and
    /// cancellation checkpoints. A contiguous numeric prefix already lives in the immutable
    /// root. Only atoms after a gap or inside a nested value need storage during traversal.
    /// </summary>
    internal bool TryLanguageAtomsObserved(
        long maxItems,
        ValueTraversalObservations? observations,
        out IReadOnlyList<Decimal128> atoms,
        Evaluation.EvaluationBudget? budget = null)
    {
        IReadOnlyList<Result> items;
        switch (this)
        {
            case Atom(var single):
                atoms = maxItems < 1 ? [] : [single];
                return maxItems >= 1;
            case SequenceValue(var rootItems):
                items = rootItems;
                break;
            case ListValue(var rootItems):
                items = rootItems;
                break;
            default:
                atoms = [];
                return true;
        }

        var collected = new CollectedLanguageAtoms(items);
        atoms = collected;

        observations?.RecordLanguageAtomsStructureExpansion();

        // Indexed continuation frames (see the depth note on the class): the collected list
        // is the required output, and every open structure keeps its OWN frame — carrying
        // the node and the collected count at its entry — so a completed structure's run of
        // atoms, collected[start .. start + length), is recognized and memoized (see the DAG
        // note). Atoms are deliberately collected per PATH — that is this collector's
        // contract, bounded by maxItems — and a structure's atoms do not depend on where it
        // is reached, so a later shared occurrence REPLAYS the recorded run instead of
        // re-descending: the same atoms in the same order, copied from the output itself.
        // A length-0 run is the former atomless-node memo and is skipped outright.
        var suspended = new Stack<(Result Node, IReadOnlyList<Result> Items, int Next, int CollectedAtEntry)>();
        Dictionary<Result, (int Start, int Length)>? runs = null;
        Result node = this;
        var next = 0;
        var collectedAtEntry = 0;
        // Slot reads plus replayed atoms since the last cancellation checkpoint. Observing
        // cancellation charges nothing: the run already paid for the value when it built it.
        long uncheckedUnits = 0;

        while (true)
        {
            if (next >= items.Count)
            {
                if (suspended.Count == 0) return true;

                // The structure completed, so every later occurrence contributes exactly this
                // run. Recorded once: an acyclic value never reaches an open frame's node again.
                runs ??= new Dictionary<Result, (int Start, int Length)>(ReferenceEqualityComparer.Instance);
                runs[node] = (collectedAtEntry, collected.Count - collectedAtEntry);

                (node, items, next, collectedAtEntry) = suspended.Pop();
                continue;
            }

            var child = items[next];
            next++;
            observations?.RecordLanguageAtomsSlotInspection();
            if (++uncheckedUnits >= ValueSemanticComparer.UnitsPerCharge)
            {
                uncheckedUnits = 0;
                observations?.RecordLanguageAtomsCancellationCheckpoint();
                budget?.ObserveCancellation();
            }

            IReadOnlyList<Result> childItems;
            switch (child)
            {
                case Atom atom:
                    if (collected.Count >= maxItems) return false;
                    collected.Add(atom, suspended.Count == 0 ? next - 1 : -1);
                    continue;
                case SequenceValue(var sequenceItems):
                    childItems = sequenceItems;
                    break;
                case ListValue(var listItems):
                    childItems = listItems;
                    break;
                default:
                    continue; // strings and any other non-numeric leaves contribute no atoms
            }

            if (childItems.Count == 0) continue;

            if (runs is not null && runs.TryGetValue(child, out var run))
            {
                observations?.RecordLanguageAtomsRunReplay();
                if (run.Length == 0) continue;

                // Exactly what re-descending would append: the whole run when it fits, else
                // its first `room` atoms and then the refusal its next atom would cause.
                var room = maxItems - collected.Count;
                var copied = run.Length <= room ? run.Length : (int)Math.Max(room, 0L);
                // Capacity first, so a replay copying the earlier run to the end reads storage
                // that stays in place. Split at each checkpoint so even one long replay is
                // cancellable and leftover units are never dropped.
                collected.EnsureReplayCapacity(copied);
                for (var replayed = 0; replayed < copied;)
                {
                    var chunk = (int)Math.Min(copied - replayed,
                        ValueSemanticComparer.UnitsPerCharge - uncheckedUnits);
                    collected.Replay(run.Start + replayed, chunk);
                    replayed += chunk;
                    uncheckedUnits += chunk;
                    if (uncheckedUnits >= ValueSemanticComparer.UnitsPerCharge)
                    {
                        uncheckedUnits = 0;
                        observations?.RecordLanguageAtomsCancellationCheckpoint();
                        budget?.ObserveCancellation();
                    }
                }

                if (copied < run.Length) return false;
                continue;
            }

            observations?.RecordLanguageAtomsStructureExpansion();
            suspended.Push((node, items, next, collectedAtEntry));
            (node, items, next, collectedAtEntry) = (child, childItems, 0, collected.Count);
        }
    }

    // The first PrefixCount output slots are numeric items of the root in place. Once a
    // nested or later noncontiguous atom is seen, keep its reference and every later one.
    // The builtin constructs fresh numbers only after reserving the completed output.
    private sealed class CollectedLanguageAtoms(IReadOnlyList<Result> root) : IReadOnlyList<Decimal128>
    {
        private int prefixCount;
        private readonly List<Atom> tail = [];

        public int Count => prefixCount + tail.Count;

        public Decimal128 this[int index] =>
            index < prefixCount ? ((Atom)root[index]).Value : tail[index - prefixCount].Value;

        public void Add(Atom atom, int rootIndex)
        {
            if (rootIndex == prefixCount && tail.Count == 0)
                prefixCount++;
            else
                tail.Add(atom);
        }

        // Every replayed run came from a nested node, so its atoms already lie in the tail.
        public void EnsureReplayCapacity(int count) => tail.EnsureCapacity(checked(tail.Count + count));

        public void Replay(int start, int count)
        {
            ReadOnlySpan<Atom> run = System.Runtime.InteropServices.CollectionsMarshal.AsSpan(tail)
                .Slice(start - prefixCount, count);
            tail.AddRange(run);
        }

        public IEnumerator<Decimal128> GetEnumerator()
        {
            for (var i = 0; i < Count; i++)
                yield return this[i];
        }

        System.Collections.IEnumerator System.Collections.IEnumerable.GetEnumerator() => GetEnumerator();
    }

    /// <summary>
    /// Host-boundary numeric flattening used by <c>Evaluator.RunFlat</c>,
    /// <c>RunResult.Success.TryGetHostAtoms</c> and <c>KatLangEngine.EvaluateToAtoms</c>: the
    /// numeric atoms reachable
    /// through sequence AND exact list boundaries, so collection-builtin
    /// results surface their numeric contents to embedding hosts. This is a
    /// host projection, not language semantics: the <c>atoms</c> builtin
    /// collects through its own separate collector (<see cref="LanguageAtoms"/>)
    /// and returns one exact list value rather than host numbers, and no
    /// in-language conversion between lists and sequences is implied. Strings
    /// and Boolean values have no numeric projection and are omitted.
    /// Lean: <c>Result.hostAtoms</c>.
    /// </summary>
    internal IReadOnlyList<Decimal128> ToHostAtoms()
    {
        _ = TryToHostAtoms(long.MaxValue, out var atoms);
        return atoms;
    }

    /// <summary>
    /// Bounded form of <see cref="ToHostAtoms"/>: stops as soon as more than
    /// <paramref name="maxItems"/> host atoms have been produced and returns <c>false</c>.
    ///
    /// <para>The host projection opens BOTH sequence and list boundaries recursively, so
    /// like <see cref="TryLanguageAtoms"/> it can produce far more atoms than the value has
    /// item slots, and like it the atom bound alone cannot bound the WORK: every completed
    /// nested structure's run of atoms is memoized and REPLAYED at its later shared
    /// occurrences (see the DAG note on the class), so each distinct nested structure's slots
    /// are read once and the rest is copying output. It is a separate traversal from the
    /// language-level collector on purpose: the two are distinct contracts and must not drift
    /// through shared code.</para>
    ///
    /// <para><paramref name="cancellationToken"/> (the flat entry points and the engine's
    /// source-to-atoms conveniences pass their evaluation token, and
    /// <c>RunResult.Success.TryGetHostAtoms</c> its caller's own; the projection runs after
    /// evaluation, outside any budget) is
    /// observed once per <see cref="ValueSemanticComparer.UnitsPerCharge"/> units of work —
    /// slot reads plus replayed atoms — so a host can stop a wide projection mid-walk.
    /// Nothing is charged.</para>
    /// </summary>
    internal bool TryToHostAtoms(
        long maxItems, out IReadOnlyList<Decimal128> atoms, CancellationToken cancellationToken = default)
        => TryToHostAtomsCore(maxItems, observations: null, out atoms, cancellationToken);

    /// <summary>
    /// <see cref="TryToHostAtoms"/> with a passive observer recording the structural work
    /// the projection walk performs. The observer changes neither the produced atoms, the
    /// verdict, the memoization, the cancellation checkpoints, nor the traversal order, and
    /// belongs to one measured operation. Used only by the shared-value-graph complexity
    /// regressions.
    /// </summary>
    internal bool TryToHostAtomsObserved(
        long maxItems,
        ValueTraversalObservations observations,
        out IReadOnlyList<Decimal128> atoms,
        CancellationToken cancellationToken = default)
        => TryToHostAtomsCore(maxItems, observations, out atoms, cancellationToken);

    private bool TryToHostAtomsCore(
        long maxItems,
        ValueTraversalObservations? observations,
        out IReadOnlyList<Decimal128> atoms,
        CancellationToken cancellationToken = default)
    {
        // The host projection is PUBLISHED (RunResult.Success.TryGetHostAtoms, Evaluator.RunFlat): hand out
        // a read-only view of the list being filled, so no consumer can change it through a cast.
        var collected = new List<Decimal128>();
        atoms = SafeReadOnlyCollection.OverList(collected);

        IReadOnlyList<Result> items;
        switch (this)
        {
            case Atom(var single):
                if (collected.Count >= maxItems) return false;
                collected.Add(single);
                return true;
            case Str:
                return true;
            case SequenceValue(var rootItems):
                items = rootItems;
                break;
            case ListValue(var rootItems):
                items = rootItems;
                break;
            default:
                return true;
        }

        observations?.RecordHostAtomsStructureExpansion();

        // Indexed continuation frames (see the depth note on the class): the collected list
        // is the required output, and every open structure keeps its OWN frame — carrying
        // the node and the collected count at its entry — so a completed structure's run of
        // host atoms, collected[start .. start + length), is recognized and memoized (see the
        // DAG note). Atoms are deliberately produced per PATH — that is this projection's
        // contract, bounded by maxItems — and a structure's atoms do not depend on where it
        // is reached, so a later shared occurrence REPLAYS the recorded run instead of
        // re-descending: the same atoms in the same order, copied from the output itself.
        // A length-0 run is the former atomless-node memo and is skipped outright.
        var suspended = new Stack<(Result Node, IReadOnlyList<Result> Items, int Next, int CollectedAtEntry)>();
        Dictionary<Result, (int Start, int Length)>? runs = null;
        Result node = this;
        var next = 0;
        var collectedAtEntry = 0;
        // Slot reads plus replayed atoms since the last cancellation checkpoint. The projection
        // runs after evaluation over a value the run already paid for, so it charges nothing.
        long uncheckedUnits = 0;

        while (true)
        {
            if (next >= items.Count)
            {
                if (suspended.Count == 0) return true;

                // The structure completed, so every later occurrence contributes exactly this
                // run. Recorded once: an acyclic value never reaches an open frame's node again.
                runs ??= new Dictionary<Result, (int Start, int Length)>(ReferenceEqualityComparer.Instance);
                runs[node] = (collectedAtEntry, collected.Count - collectedAtEntry);

                (node, items, next, collectedAtEntry) = suspended.Pop();
                continue;
            }

            var child = items[next];
            next++;
            observations?.RecordHostAtomsSlotInspection();
            if (++uncheckedUnits >= ValueSemanticComparer.UnitsPerCharge)
            {
                uncheckedUnits = 0;
                observations?.RecordHostAtomsCancellationCheckpoint();
                cancellationToken.ThrowIfCancellationRequested();
            }

            IReadOnlyList<Result> childItems;
            switch (child)
            {
                case Atom(var n):
                    if (collected.Count >= maxItems) return false;
                    collected.Add(n);
                    continue;
                case Str:
                    continue;
                case SequenceValue(var sequenceItems):
                    childItems = sequenceItems;
                    break;
                case ListValue(var listItems):
                    childItems = listItems;
                    break;
                default:
                    continue;
            }

            if (childItems.Count == 0) continue;

            if (runs is not null && runs.TryGetValue(child, out var run))
            {
                observations?.RecordHostAtomsRunReplay();
                if (run.Length == 0) continue;

                // Exactly what re-descending would produce: the whole run when it fits, else
                // its first `room` atoms and then the refusal its next atom would cause.
                var room = maxItems - collected.Count;
                var copied = run.Length <= room ? run.Length : (int)Math.Max(room, 0L);
                // Capacity first, so the span over the list's own storage stays valid while
                // AddRange copies the earlier run to the end. Split at each checkpoint so
                // even one long replay is cancellable and leftover units are never dropped.
                collected.EnsureCapacity(checked(collected.Count + copied));
                for (var replayed = 0; replayed < copied;)
                {
                    var chunk = (int)Math.Min(copied - replayed,
                        ValueSemanticComparer.UnitsPerCharge - uncheckedUnits);
                    ReadOnlySpan<Decimal128> replay = System.Runtime.InteropServices.CollectionsMarshal
                        .AsSpan(collected).Slice(run.Start + replayed, chunk);
                    collected.AddRange(replay);
                    replayed += chunk;
                    uncheckedUnits += chunk;
                    if (uncheckedUnits >= ValueSemanticComparer.UnitsPerCharge)
                    {
                        uncheckedUnits = 0;
                        observations?.RecordHostAtomsCancellationCheckpoint();
                        cancellationToken.ThrowIfCancellationRequested();
                    }
                }

                if (copied < run.Length) return false;
                continue;
            }

            observations?.RecordHostAtomsStructureExpansion();
            suspended.Push((node, items, next, collectedAtEntry));
            (node, items, next, collectedAtEntry) = (child, childItems, 0, collected.Count);
        }
    }

    /// <summary>
    /// Count emitted top-level values when this result is already in hand.
    /// Empty results emit 0. Any numeric, Boolean, string, or non-empty sequence value
    /// counts as one value. List values ALWAYS count as one visible value,
    /// including the empty list <c>[]</c> — only the empty SEQUENCE value
    /// <c>()</c> is the invisible-able empty result.
    ///
    /// Lean: <c>Result.valueCount</c>. The emitted count of every value boundary (VAL-06):
    /// property reads, call results — <c>map</c>/<c>reduce</c> callback results included —,
    /// builtin results, selection and callback items.
    /// </summary>
    internal int ValueCount()
    {
        return this switch
        {
            SequenceValue(var items) when items.Count == 0 => 0,
            _ => 1,
        };
    }

    /// <summary>
    /// The Boolean view of a value, for every consumer that REQUIRES a condition or
    /// predicate (<c>if</c>, <c>filter</c>, the <c>while</c> continuation flag,
    /// <c>not</c>, <c>and</c>, <c>or</c>, <c>xor</c>). Only a <see cref="Bool"/> qualifies;
    /// a redundant singleton sequence boundary normalizes away exactly as
    /// <see cref="AsNum"/> does for numbers (<c>(true)</c> is <c>true</c>). Numbers have
    /// NO truth value — there is no <c>0</c>/nonzero convention — and neither do strings,
    /// multi-item sequence values, the empty sequence value, or lists; the consumer reports
    /// a <c>null</c> as the value-kind error naming its role.
    /// Lean: <c>Result.asBool?</c>.
    /// </summary>
    public bool? AsBool() => BooleanOf(ScalarViewTerminal(observations: null));

    /// <summary>
    /// <see cref="AsBool"/> with a passive observer recording the sequence boundaries the view
    /// reads (<see cref="ValueTraversalObservations.ScalarViewSequenceInspectionCount"/>). The
    /// observer changes neither the answer nor the walk. Used only by the scalar-view regressions.
    /// </summary>
    internal bool? AsBoolObserved(ValueTraversalObservations observations)
        => BooleanOf(ScalarViewTerminal(observations));

    private static bool? BooleanOf(Result terminal) => terminal switch
    {
        Bool(var b) => b,
        _ => null,
    };

    /// <summary>
    /// Strict numeric extraction for numeric collection builtins such as
    /// <c>min</c>, <c>max</c>, <c>sum</c>, and <c>avg</c>.
    /// Accepts exactly one numeric atom and rejects all other value kinds.
    /// Lean: <c>Result.singleAtomicNumber?</c>.
    /// </summary>
    internal Decimal128? SingleAtomicNumber()
    {
        return this switch
        {
            Atom(var n) => n,
            _ => null,
        };
    }

    /// <summary>
    /// Try to get as a single number.
    /// Returns null if the result is not a single atom (after normalization).
    /// List values never coerce to numbers, not even <c>[5]</c>.
    /// Lean: Result.asInt?
    /// </summary>
    public Decimal128? AsNum() => NumberOf(ScalarViewTerminal(observations: null));

    /// <summary>
    /// <see cref="AsNum"/> with a passive observer recording the sequence boundaries the view
    /// reads (<see cref="ValueTraversalObservations.ScalarViewSequenceInspectionCount"/>). The
    /// observer changes neither the answer nor the walk. Used only by the scalar-view regressions.
    /// </summary>
    internal Decimal128? AsNumObserved(ValueTraversalObservations observations)
        => NumberOf(ScalarViewTerminal(observations));

    private static Decimal128? NumberOf(Result terminal) => terminal switch
    {
        Atom(var n) => n, // the stored Decimal128, quantum and zero sign included
        Str _ => null,
        Bool _ => null, // Booleans are not numbers: no implicit conversion
        SequenceValue _ => null, // a deciding boundary: empty or multi-item, never one number
        ListValue _ => null,
        CallReference _ => null, // a call reference is no number
    };

    /// <summary>
    /// The value a SCALAR view (<see cref="AsNum"/>, <see cref="AsBool"/>) decides on: this value
    /// with every redundant singleton sequence wrapper peeled, iteratively, so a deep unary spine
    /// costs no host stack. Peeling stops at the first value that is not a one-item sequence.
    ///
    /// <para>This is the scalar answer of <see cref="Normalize"/> without the rebuild. A sequence's
    /// normal form keeps its item count (Lean <c>Result.normalize</c> maps its items) and collapses
    /// to its one normalized child exactly when that count is one; a list keeps its boundary; a leaf
    /// is its own normal form. So a value normalizes to a scalar if and only if peeling reaches that
    /// scalar, and it is the same object — the exact <see cref="Decimal128"/> payload survives. An
    /// empty or multi-item sequence, or a list, at the stopping point can never become a scalar,
    /// however normalizable its children are, so they are never read: the work is the unary depth
    /// plus at most one deciding sequence, independent of the width of the value that decides the
    /// answer, and nothing is allocated.</para>
    ///
    /// <para>One helper serves both views so the rule is stated once. It is inlined, so peeling
    /// adds no call and the public views' <c>null</c> observer folds away.</para>
    ///
    /// <para>In <c>KatLangArityLaws/ScalarViewPeeling.lean</c>, <c>asInt_eq_numberOf_terminal</c>
    /// and <c>asBool_eq_booleanOf_terminal</c> equate Lean's scalar views with <see cref="NumberOf"/>
    /// and <see cref="BooleanOf"/> as modeled on the peeled terminal. Lean's numeric payload is an
    /// <c>Int</c>. The C# scalar-view regressions check the stored <see cref="Decimal128"/> bits.</para>
    /// </summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private Result ScalarViewTerminal(ValueTraversalObservations? observations)
    {
        var value = this;
        while (value is SequenceValue(var items))
        {
            observations?.RecordScalarViewSequenceInspection();
            if (items.Count != 1)
                break;
            value = items[0];
        }

        return value;
    }

    /// <summary>
    /// Top-level items of a MULTI-ITEM counted result: a sequence value's items;
    /// any other value (a number, Boolean, string, or list) is itself. This is not
    /// an opening operation — call binding never uses it (every non-spread argument
    /// is ONE item) — it only recovers the rows a multi-output body emitted and
    /// serves as the non-list branch of the one-level view below. It keeps a list
    /// whole, so it is no opener itself. The explicit openers are the ONE one-level
    /// view (<see cref="ProjectionItems"/>, the postfix-selection RECEIVER's
    /// positions — never the selected element), which the spread marker reads as
    /// <see cref="SpreadItems"/> (assignment deconstruction's unpacking receiver
    /// also uses it) and a collection builtin as the builtin collection-item view
    /// (the bound collection argument after ordinary fixed binding), and the
    /// kind-specific structural patterns (<see cref="SequencePatternItems"/>,
    /// <see cref="ListPatternItems"/>). The one-level view opens a sequence and a
    /// list alike; a structural pattern opens only its own kind.
    /// Lean: <c>Result.toItems</c>.
    /// </summary>
    internal IReadOnlyList<Result> ToItems()
    {
        return this switch
        {
            Atom or Str or Bool or CallReference => [this],
            SequenceValue(var items) => items,
            ListValue _ => [this],
        };
    }

    /// <summary>
    /// THE ONE-LEVEL VIEW: the immediate positions of a stored value. A sequence
    /// value or exact list value offers its immediate elements exactly as stored,
    /// nested collections included; an empty collection has no positions; every
    /// other value follows <see cref="ToItems"/> and offers ITSELF as the single
    /// position — a number, a Boolean, a string (the empty string included) and
    /// an internal handle (a call reference, an argument view) alike.
    ///
    /// <para>This is THE ONE implementation of that decision. Postfix selection
    /// (<see cref="Index"/>), the spread marker (<see cref="SpreadItems"/>) and
    /// the post-binding collection view of a collection builtin
    /// (<c>Evaluator.BuiltinCollectionItems</c>) are its three readers and add no
    /// rule of their own. As a selection receiver's view it decides WHICH
    /// positions exist and never opens the selected element, which
    /// <see cref="Index"/> returns exactly as stored (a nested list stays one
    /// opaque list, a nested sequence value stays one sequence value).</para>
    ///
    /// <para>It copies nothing: a collection answers with its own stored read-only
    /// view (the object <c>Items</c> returns), and any other value with a fresh
    /// one-element list. It is pure and reads no position, so a list evaluated on
    /// demand never reaches it: every consumer reads such a list through its
    /// position source first, and <see cref="ListValue.Items"/> throws for one
    /// here as everywhere. Each consumer keeps its own cases around the view:
    /// when it discovers or demands a position, and how it treats an argument
    /// view.</para>
    /// Lean: <c>Result.projectionItems</c>.
    /// </summary>
    internal IReadOnlyList<Result> ProjectionItems()
    {
        return this switch
        {
            ListValue(var items) => items,
            _ => ToItems(),
        };
    }

    /// <summary>
    /// Item view used by the spread expression (<c>expr*</c>): spread opens
    /// exactly ONE structure boundary, and what it opens are the value's immediate
    /// positions, so this IS the one-level view <see cref="ProjectionItems"/> under
    /// the spread marker's name.
    /// Sequence values and exact list values open to their immediate items;
    /// any other value supplies itself as one item. Spread readers handle an
    /// argument view before consulting this method. A value spread refuses the
    /// view. When the last star of a supply spread opens the view, it transports
    /// the original argument cells in order.
    /// Lean: <c>Result.spreadItems</c>.
    /// </summary>
    internal IReadOnlyList<Result> SpreadItems() => ProjectionItems();

    /// <summary>
    /// STRUCTURAL PATTERN DELIMITERS SELECT THE VALUE KIND THEY DESTRUCTURE (September 2026):
    /// the elements a SEQUENCE pattern <c>(p1, …, pn)</c> binds against — a sequence value's
    /// elements, and <c>null</c> for every other value. A list is never opened by a sequence
    /// pattern and a scalar is never a one-item structure. The ONE rule shared by the ordinary
    /// binder, the counted callback binder and the family matchers.
    /// Lean: <c>Result.sequencePatternItems?</c>.
    /// </summary>
    internal IReadOnlyList<Result>? SequencePatternItems()
        => this is SequenceValue(var items) ? items : null;

    /// <summary>
    /// The elements a LIST pattern <c>[p1, …, pn]</c> binds against — a list value's elements,
    /// and <c>null</c> for every other value (never a sequence, never a scalar). Lists keep
    /// every cardinality. Lean: <c>Result.listPatternItems?</c>.
    /// </summary>
    internal IReadOnlyList<Result>? ListPatternItems()
        => this is ListValue(var items) ? items : null;

    /// <summary>
    /// SELECTION IS A VALUE BOUNDARY: postfix selection <c>[i]</c> selects one top-level position
    /// of a sequence or exact list target and returns the stored element as
    /// ONE value — it never opens it. A selected sequence value stays one
    /// sequence value, a selected list stays one exact list, and the selected
    /// value's origin is forgotten: the evaluator re-counts it through the
    /// ordinary value boundary (<see cref="ValueCount"/>), so <c>()</c>
    /// selected through any route emits zero values and everything else
    /// emits one. Only the spread marker (<see cref="SpreadItems"/>) opens a
    /// selected value. <c>first(A)</c> and <c>last(A)</c> select through the
    /// same rule. Returns <c>null</c> when <paramref name="i"/> is not a
    /// position of the target.
    /// Lean: <c>Result.select?</c>.
    /// </summary>
    internal Result? Index(int i)
    {
        var positions = ProjectionItems();
        return i >= 0 && i < positions.Count ? positions[i] : null;
    }

    /// <summary>
    /// Try to get as integer (for indexing). A value beyond the host int
    /// range can never be a valid position, so it is not an index.
    /// </summary>
    internal int? AsIndex()
    {
        var num = AsNum();
        if (num is null || !Decimal128.IsInteger(num.Value) || num < 0 || num > int.MaxValue)
            return null;
        return (int)num.Value;
    }

    /// <summary>
    /// Create a sequence value from items and normalize.
    /// </summary>
    internal static Result FromItems(IEnumerable<Result> items)
    {
        return SequenceValue.TakeOwnership(items.ToArray()).Normalize();
    }

    /// <summary>
    /// KatLang value semantics over possibly SHARED value graphs. Both walks memoize by REFERENCE
    /// identity for the duration of one top-level operation, because an immutable value is a DAG,
    /// not a tree: <c>W = [x, x]</c> applied n times builds a value with n+1 distinct nodes but
    /// 2^n root-to-leaf paths, and a walk that expands paths instead of nodes is exponential in n.
    /// The memos hold ONLY object references; they never call value equality or the structural hash
    /// on themselves, which would re-enter the very walks they bound.
    ///
    /// <para>An OPERATION comparer (<see cref="CreateOperationComparer"/>, SEC-02) runs operation
    /// twins of the two walks (<see cref="EqualsInOperation"/>, <see cref="HashInOperation"/>) over an
    /// <see cref="OperationMemo"/>: the memos then span every call of one evaluator operation, the
    /// walks retain COMPLETED knowledge and hashes of the pairs and nodes worth retaining, and every
    /// child slot inspected and expanded structure completed is charged to the run's budget in small
    /// blocks. The per-call walks below are unchanged by it. Without it, the memos died
    /// with each top-level call, so <c>contains</c> over N references to one deep value re-walked it
    /// N times — O(N × D) uncharged, uncancellable work from O(N + D) construction.</para>
    ///
    /// <para>All three equality walks — the evaluator's operation walk and single-comparison walk
    /// (<see cref="EqualsSingleWalk"/>), and the per-call walk of the context-free
    /// <see cref="ValueComparer"/> — keep EQUAL knowledge as equivalence classes of references
    /// (<see cref="ReferenceClasses"/>), not as exact pairs. Their equal structural memo is O(distinct nodes reached),
    /// so two equal values whose internal sharing differs cost O(|A| + |B|), never |A|·|B| pairs.
    /// The context-free walk's classes belong to one call and use the committed layer only: it
    /// returns false at its first mismatch and drops them, so it needs no undo log. It and the
    /// single-comparison walk keep them as <see cref="CommittedReferenceClasses"/>, one parent
    /// entry per union; the operation walk keeps the stamped two-layer form.</para>
    /// </summary>
    internal sealed class ValueSemanticComparer : IEqualityComparer<Result>
    {
        private readonly ValueTraversalObservations? observations;
        private readonly OperationMemo? operation;

        internal ValueSemanticComparer(ValueTraversalObservations? observations)
            : this(observations, operation: null)
        {
        }

        private ValueSemanticComparer(ValueTraversalObservations? observations, OperationMemo? operation)
        {
            this.observations = observations;
            this.operation = operation;
        }

        /// <summary>A fresh operation comparer (see <see cref="CreateOperationComparer"/>).</summary>
        internal static ValueSemanticComparer ForOperation(
            Evaluation.EvaluationBudget budget, ValueTraversalObservations? observations)
            => new(observations, new OperationMemo(budget));

        /// <summary>
        /// One charged evaluator comparison (SEC-02-FU, <see cref="EvaluatorValueEquals"/>) over a fresh
        /// memo for exactly that comparison: the single-comparison walk (<see cref="EqualsSingleWalk"/>,
        /// SEC-02-FU2) and its charges, retaining only what the comparison itself can meet again (the
        /// DAG pairs it descends through), never a verdict only a later comparison could read. The
        /// pending units are flushed at the end — a refusal of that final partial batch is the
        /// comparison's error — and the memo is dropped with the call whatever the outcome.
        /// </summary>
        internal static EvalResult<bool> SingleChargedEquals(
            Result x, Result y, Evaluation.EvaluationBudget budget, ValueTraversalObservations? observations)
        {
            ArgumentNullException.ThrowIfNull(budget);
            if (ReferenceEquals(x, y))
                return EvalResult<bool>.Ok(true);

            // The comparison owns its memo outright, so no comparer object or walk guard is needed:
            // the memo dies here whatever happens, and a refusal or cancellation simply drops it.
            var op = new OperationMemo(budget);
            bool equal;
            try
            {
                equal = (x, y) switch
                {
                    (Str(var left), Str(var right)) => StringEqualsInOperation(op, x, y, left, right, observations),
                    (SequenceValue(var left), SequenceValue(var right)) when left.Count == right.Count
                        => EqualsSingleWalk(op, observations, left, right),
                    (ListValue(var left), ListValue(var right)) when left.Count == right.Count
                        => EqualsSingleWalk(op, observations, left, right),
                    // Nothing to walk (see RequiresChargedWalk): the context-free verdict.
                    _ => SharedValueComparer.Equals(x, y),
                };
            }
            catch (Evaluation.StructuralWorkRefusedException refused)
            {
                return refused.Error;
            }

            var error = op.Flush(observations);
            return error is null ? EvalResult<bool>.Ok(equal) : error;
        }

        /// <summary>
        /// Work units between two budget charges of an operation comparer: the bound on structural
        /// work between two host-cancellation observations. A unit is one child inspection or one
        /// structure completion — O(1) work: a leaf comparison or hash, at most one memo probe — or
        /// <see cref="StringCharsPerUnit"/> code units of string payload (see there).
        /// </summary>
        internal const int UnitsPerCharge = 256;

        /// <summary>
        /// UTF-16 code units of string payload per work unit (SEC-02-FU). An operation walk charges a
        /// string equality whose two texts are distinct objects of EQUAL length (only then can ordinal
        /// equality read past the length check), and a string hash, <c>length / StringCharsPerUnit</c>
        /// units BEFORE the runtime's vectorized comparison or hash runs — a deterministic upper bound
        /// of the payload it reads, never a timing measure. A string shorter than this adds nothing,
        /// so ordinary short strings keep the plain one-unit inspection cost. The comparison or hash
        /// itself stays one native call: no checkpoint lies inside it, so the longest uninterruptible
        /// payload operation is one string of at most <see cref="EvaluationLimits.MaxSupportedStringLength"/>
        /// code units, whose units are charged — and cancellation observed — just before it.
        /// </summary>
        internal const int StringCharsPerUnit = 64;

        /// <summary>
        /// Whether one evaluator-owned comparison of <paramref name="x"/> and <paramref name="y"/> has
        /// work worth charging (see <see cref="EvaluatorValueEquals"/>): two non-empty structures of one
        /// kind and count, or two distinct equal-length strings of at least
        /// <see cref="StringCharsPerUnit"/> code units. Every other pair the context-free comparer
        /// decides in O(1).
        /// </summary>
        internal static bool RequiresChargedWalk(Result x, Result y)
            => x switch
            {
                // Scalars first: an ordinary comparison is of numbers or Booleans.
                Atom or Bool or CallReference => false,
                SequenceValue(var left) => y is SequenceValue(var right)
                    && left.Count != 0 && left.Count == right.Count && !ReferenceEquals(x, y),
                ListValue(var left) => y is ListValue(var right)
                    && left.Count != 0 && left.Count == right.Count && !ReferenceEquals(x, y),
                Str(var left) => y is Str(var right) && RequiresChargedStringWalk(left, right),
            };

        /// <summary>
        /// Whether comparing <paramref name="left"/> with <paramref name="right"/> reads string payload
        /// worth charging: two distinct texts of one length of at least <see cref="StringCharsPerUnit"/>
        /// code units (see <see cref="RequiresChargedWalk"/>).
        /// </summary>
        internal static bool RequiresChargedStringWalk(string left, string right)
            => left.Length >= StringCharsPerUnit
                && left.Length == right.Length
                && !ReferenceEquals(left, right);

        /// <summary>
        /// One charged comparison through this operation comparer (SEC-02-FU): the verdict, after the
        /// walk's pending work units are flushed to the budget, or the budget's refusal. Unlike
        /// <see cref="CompleteOperation"/> it keeps the memos, so one evaluator activation that decides
        /// several related comparisons — the repeated names of one binder head — reuses the verdicts of
        /// the shared subgraphs it already walked. A refused or cancelled comparison retires the
        /// comparer, exactly like a refused walk of <c>contains</c>.
        /// </summary>
        internal EvalResult<bool> TryEquals(Result x, Result y)
        {
            if (operation is null)
                throw new InvalidOperationException("Only an operation comparer charges a comparison.");

            bool equal;
            try
            {
                equal = Equals(x, y);
            }
            catch (Evaluation.StructuralWorkRefusedException refused)
            {
                return refused.Error;
            }

            operation.EnterWalk();
            var error = operation.Flush(observations);
            if (error is not null)
                operation.Release();
            operation.ExitWalk();
            return error is null ? EvalResult<bool>.Ok(equal) : error;
        }

        // Value-kind tags mixed into every structural hash, so a list value never hashes like a
        // sequence value over the same elements. These are the tags the previous streaming hash
        // used, kept for continuity of the recipe.
        private const int AtomTag = 0;
        private const int StrTag = 1;
        private const int SequenceTag = 2;
        private const int ListTag = 3;
        private const int BoolTag = 4;
        private const int CallReferenceTag = 5;

        /// <summary>
        /// Placeholder stored for a structure node while its own hash is still being folded, and
        /// the contribution of a value that is neither leaf nor structure. KatLang values cannot be
        /// cyclic — every <see cref="Result"/> is immutable and built from children that already
        /// exist, and public construction snapshots its input — so a node can never be
        /// re-encountered while it is still in progress, and this placeholder is never read for any
        /// constructible value. Seeding it anyway costs one dictionary write per node and makes the
        /// walk TOTAL: an invariant-violating aliased graph terminates with an arbitrary but stable
        /// hash instead of looping forever inside the host.
        /// </summary>
        private const int InProgressHash = 0;

        public bool Equals(Result? x, Result? y)
        {
            if (ReferenceEquals(x, y)) return true;
            if (x is null || y is null) return false;

            IReadOnlyList<Result> leftItems;
            IReadOnlyList<Result> rightItems;
            switch (x, y)
            {
                // Atom equality uses Decimal128.Equals VALUE semantics, not the IEEE
                // `==` operator: NaN is the same value as NaN and quantum (trailing
                // zeros) is ignored, exactly like .NET floating-point collection
                // semantics. Structural equality must stay a reflexive equivalence
                // relation — the reference fast path, the reference classes, and
                // every hashed consumer (distinct, contains) assume it — and this is
                // the only choice consistent with GetHashCode. IEEE `NaN != NaN`
                // ordering behavior belongs to the numeric comparison OPERATORS, not
                // to structural value identity.
                case (Atom(var leftValue), Atom(var rightValue)):
                    return leftValue.Equals(rightValue);

                case (Str(var leftValue), Str(var rightValue)):
                    if (operation is null)
                        return StringComparer.Ordinal.Equals(leftValue, rightValue);
                    operation.EnterWalk();
                    var equalText = StringEqualsInOperation(operation, x, y, leftValue, rightValue, observations);
                    operation.ExitWalk();
                    return equalText;

                // Booleans compare by value and never equal a number, a string, or a
                // structure: equality is total over every kind, so `true == 1` is false.
                case (Bool(var leftValue), Bool(var rightValue)):
                    return leftValue == rightValue;

                // Call references compare by plan identity and facet (one reference object and one
                // argument view per plan, so the reference fast path above already decides every
                // equal pair); a reference never equals its own argument view.
                case (CallReference leftReference, CallReference rightReference):
                    return ReferenceEquals(leftReference.Plan, rightReference.Plan)
                        && leftReference.IsArgumentView == rightReference.IsArgumentView;

                case (SequenceValue(var left), SequenceValue(var right)):
                    if (left.Count != right.Count) return false;
                    (leftItems, rightItems) = (left, right);
                    break;

                // Lists compare structurally element by element; a list never
                // equals a sequence value, even with equal elements.
                case (ListValue(var left), ListValue(var right)):
                    if (left.Count != right.Count) return false;
                    (leftItems, rightItems) = (left, right);
                    break;

                default:
                    return false;
            }

            if (operation is not null)
                return EqualsInOperation(x, y, leftItems, rightItems);

            observations?.RecordEqualityPairExpansion();

            // Pairwise structural walk with indexed continuation frames (see
            // the depth note on the class): the registers hold the current
            // collection pair and next child index, and the stack holds one
            // suspended parent frame per open structure level — never one
            // entry per pending sibling. Pairs compare left to right, and the
            // reference fast path applies at every level so shared subtrees
            // short-circuit.
            //
            // REFERENCE CLASSES (this call only): EQUAL knowledge is equivalence classes of
            // references (CommittedReferenceClasses, union–find, committed layer only), and a nested pair is
            // skipped whenever its two references already share a class — not only when that exact
            // ordered pair was expanded before. The reference fast path above helps only when the
            // SAME object is on both sides; two independently built equal DAGs share no object at
            // all, so without a memo the walk expands paths (2^n for the n-fold [x, x] shape)
            // instead of deciding the n+1 distinct pairs, and an exact-pair memo still reaches about
            // |A|·|B| pairs when the two sides' sharing does not correspond node to node (a shift
            // register against a path-mixing DAG). Classes need one entry per distinct node reached.
            // A pair is recorded (its two references united) when it is DESCENDED INTO, before its
            // children are compared, exactly where the exact-pair memo recorded it; the top-level
            // pair is never recorded. The walk RETURNS FALSE the instant any mismatch is found
            // anywhere, and the classes die with this call, so no union of an open level is ever
            // read by a later comparison — no undo layer is needed, and the shared comparer keeps no
            // state between calls or threads. Within the call, a skip joins two truly equal values:
            // every union of a COMPLETED level is truly equal, and no chain of unions between two
            // children of the current level can pass through an OPEN ancestor's union, because equal
            // values have equal heights and both children sit strictly below every open level (the
            // correctness note on EqualsInOperation). An open ancestor itself is met again only
            // through a value reachable from itself (see InProgressHash) — were such a graph ever
            // handed in, the skip is exactly the coinductive answer and still terminates instead of
            // hanging the host.
            var suspended = new Stack<(IReadOnlyList<Result> Left, IReadOnlyList<Result> Right, int Next)>();
            CommittedReferenceClasses? classes = null;
            var next = 0;

            while (true)
            {
                if (next >= leftItems.Count)
                {
                    if (suspended.Count == 0) return true;
                    (leftItems, rightItems, next) = suspended.Pop();
                    continue;
                }

                var left = leftItems[next];
                var right = rightItems[next];
                next++;

                if (ReferenceEquals(left, right)) continue;
                if (left is null || right is null) return false;

                IReadOnlyList<Result> childLeft;
                IReadOnlyList<Result> childRight;
                switch (left, right)
                {
                    // Same Decimal128.Equals value semantics as the top-level atom case.
                    case (Atom(var leftValue), Atom(var rightValue)):
                        if (!leftValue.Equals(rightValue)) return false;
                        continue;

                    case (Str(var leftValue), Str(var rightValue)):
                        if (!StringComparer.Ordinal.Equals(leftValue, rightValue)) return false;
                        continue;

                    case (Bool(var leftValue), Bool(var rightValue)):
                        if (leftValue != rightValue) return false;
                        continue;

                    case (CallReference leftReference, CallReference rightReference):
                        if (!ReferenceEquals(leftReference.Plan, rightReference.Plan)
                            || leftReference.IsArgumentView != rightReference.IsArgumentView) return false;
                        continue;

                    case (SequenceValue(var childLeftItems), SequenceValue(var childRightItems)):
                        if (childLeftItems.Count != childRightItems.Count) return false;
                        (childLeft, childRight) = (childLeftItems, childRightItems);
                        break;

                    case (ListValue(var childLeftItems), ListValue(var childRightItems)):
                        if (childLeftItems.Count != childRightItems.Count) return false;
                        (childLeft, childRight) = (childLeftItems, childRightItems);
                        break;

                    default:
                        return false;
                }

                // Equal empty collections are decided by the count check alone.
                if (childLeft.Count == 0) continue;

                // Allocated on the first nested descent, so a comparison that never leaves the top
                // level (two flat collections of leaves) allocates no memo at all. Union returns
                // false when the two references already share a class: known equal, skipped.
                if (!(classes ??= new CommittedReferenceClasses()).Union(left, right)) continue;

                observations?.RecordEqualityPairExpansion();

                // Tail descent: a parent with no children left to visit has no
                // continuation worth suspending.
                if (next < leftItems.Count)
                    suspended.Push((leftItems, rightItems, next));
                (leftItems, rightItems, next) = (childLeft, childRight, 0);
            }
        }

        public int GetHashCode(Result obj)
        {
            // Structural hash COMPOSED BOTTOM-UP: every node mixes its kind tag, its child count,
            // and its children's hashes, so one node contributes exactly one int — and that int can
            // be memoized by reference and replayed at every later occurrence of the same shared
            // node. The previous walk streamed each reachable node's tokens into ONE accumulator in
            // pre-order, a shape that admits no memoization at all: a subtree's contribution
            // depends on the accumulator state and queue position it lands in, so it can only be
            // reproduced by re-walking the subtree, once per path reaching it (exponential on a
            // shared DAG). Composition is therefore required here, not a convenience.
            //
            // The equality contract is preserved BY CONSTRUCTION: equal values have the same kind
            // tag and child count and pairwise-equal children, so by induction they fold to the
            // same hash (Decimal128.Equals-equal numbers and ordinal-equal strings already hash
            // equal — Decimal128.GetHashCode is quantum-insensitive and NaN-consistent). Hash VALUES
            // are not observable and never were — System.HashCode is seeded per process, so they
            // already differed between runs, and no KatLang result depends on them (distinct keeps
            // input order and uses its set only as a duplicate filter).
            if (operation is not null && obj is Str(var hashedText))
            {
                // TryHashLeaf's recipe with the text's ordinal hash charged and memoized (SEC-02-FU):
                // HashCode.Add(text, comparer) adds exactly comparer.GetHashCode(text).
                operation.EnterWalk();
                var textHash = StringHashInOperation(operation, obj, hashedText);
                operation.ExitWalk();
                var stringLeaf = new HashCode();
                stringLeaf.Add(StrTag);
                stringLeaf.Add(textHash);
                return stringLeaf.ToHashCode();
            }
            if (TryHashLeaf(obj, out var leafHash))
                return leafHash;
            if (!TryOpenStructure(obj, out var tag, out var items))
                return InProgressHash;
            if (operation is not null)
                return HashInOperation(obj, tag, items);

            // Post-order visit with indexed continuation frames (see the depth note on the class):
            // the registers hold the node being folded, its collection, the next child index, and
            // its accumulator; the stack holds one suspended parent frame per open structure level,
            // never one entry per pending sibling. A parent must survive its last child — it still
            // has that child's hash to fold — so this walk keeps the frame the pre-order walk could
            // drop; the memo below already makes storage proportional to distinct nodes.
            //
            // NODE-HASH MEMO (this operation only): each distinct non-empty structure node is
            // expanded at most once per top-level hash, keyed by object reference. It is seeded
            // with InProgressHash at descent and overwritten with the real hash at completion.
            // Lifetime is deliberately ONE call: no hash is cached on a Result, so no per-value
            // state is added and a second GetHashCode recomputes the graph.
            var node = obj;
            var accumulator = new HashCode();
            accumulator.Add(tag);
            accumulator.Add(items.Count);
            var next = 0;

            var suspended = new Stack<(Result Node, IReadOnlyList<Result> Items, int Next, HashCode Accumulator)>();
            Dictionary<Result, int>? structureHashes = null;

            observations?.RecordHashStructureExpansion();

            while (true)
            {
                if (next >= items.Count)
                {
                    var nodeHash = accumulator.ToHashCode();
                    if (structureHashes is not null)
                        structureHashes[node] = nodeHash;
                    if (suspended.Count == 0)
                        return nodeHash;

                    (node, items, next, accumulator) = suspended.Pop();
                    accumulator.Add(nodeHash);
                    continue;
                }

                var child = items[next];
                next++;

                int childTag;
                IReadOnlyList<Result> childItems;
                switch (child)
                {
                    // A leaf streams its own tokens straight into its parent's fold, exactly as the
                    // previous walk did: it opens no path, so it needs neither a node hash of its
                    // own nor a memo entry, and folding it in place keeps flat collections at their
                    // previous cost.
                    case Atom(var number):
                        accumulator.Add(AtomTag);
                        accumulator.Add(number);
                        continue;

                    case Str(var text):
                        accumulator.Add(StrTag);
                        accumulator.Add(text, StringComparer.Ordinal);
                        continue;

                    case Bool(var flag):
                        accumulator.Add(BoolTag);
                        accumulator.Add(flag);
                        continue;

                    case CallReference reference:
                        accumulator.Add(CallReferenceTag);
                        accumulator.Add(RuntimeHelpers.GetHashCode(reference.Plan));
                        accumulator.Add(reference.IsArgumentView);
                        continue;

                    case SequenceValue(var sequenceItems):
                        (childTag, childItems) = (SequenceTag, sequenceItems);
                        break;

                    case ListValue(var listItems):
                        (childTag, childItems) = (ListTag, listItems);
                        break;

                    default:
                        continue;
                }

                if (childItems.Count == 0)
                {
                    accumulator.Add(EmptyStructureHash(childTag));
                    continue;
                }

                if (structureHashes is not null && structureHashes.TryGetValue(child, out var memoized))
                {
                    accumulator.Add(memoized);
                    continue;
                }

                // Allocated on the first nested descent, so hashing a flat collection of leaves
                // allocates no memo at all.
                structureHashes ??= new Dictionary<Result, int>(ReferenceEqualityComparer.Instance);
                structureHashes[child] = InProgressHash;

                observations?.RecordHashStructureExpansion();

                suspended.Push((node, items, next, accumulator));
                (node, items, next) = (child, childItems, 0);
                accumulator = new HashCode();
                accumulator.Add(childTag);
                accumulator.Add(childItems.Count);
            }
        }

        /// <summary>
        /// Width at which an operation walk retains a pair or node that opened no nested structure
        /// (see <see cref="EqualsInOperation"/>): re-walking a smaller one costs fewer than this many
        /// O(1) inspections, so retaining it would cost more than it saves on shallow collections.
        /// </summary>
        internal const int RetainedWidth = 16;

        /// <summary>
        /// The operation comparer's equality walk over a structure pair whose kinds and counts the
        /// top-level dispatch in <see cref="Equals(Result?, Result?)"/> already matched. Same verdict
        /// as the per-call walk there, and the same left-to-right order and early mismatch return.
        ///
        /// <para>OPERATION MEMO. Knowledge outlives the comparison. EQUAL knowledge is
        /// <see cref="OperationMemo.Classes"/>, equivalence classes of references
        /// (<see cref="ReferenceClasses"/>), so a pair is skipped whenever its two references already
        /// share a class, not only when that exact pair was met before. UNEQUAL knowledge is the exact
        /// pairs of
        /// <see cref="OperationMemo.UnequalPairs"/>: on a mismatch, the mismatching pair and every
        /// retained pair still open above it (each of their children includes the unequal pair below
        /// it). The walk keeps every frame for this — no tail-descent drop, one frame per open level,
        /// still O(depth) — and the frame records whether its pair was recorded and by which union.</para>
        ///
        /// <para>WHAT IS RECORDED, AND WHEN — exactly the points of <see cref="EqualsSingleWalk"/>, so
        /// both walks make the same class decisions in the same order. A nested pair is recorded when
        /// it ENTERS at least <see cref="RetainedWidth"/> wide, or else at its first DESCENT into a
        /// nested pair: only such a pair can be reached again along many paths of a shared DAG, and a
        /// narrower all-leaf one costs fewer inspections to re-walk than to remember. Recording is a
        /// TENTATIVE union, which also skips an open ancestor coinductively and keeps an
        /// invariant-violating cyclic graph total, exactly as in the per-call walk. When the walk
        /// returns true, every tentative union is committed. When it returns false, they are all
        /// undone and the pairs whose levels COMPLETED are re-linked: only the OPEN levels were assumed
        /// equal (see the correctness note below). The top-level pair is never recorded while its
        /// walk runs; it is recorded EQUAL or UNEQUAL afterwards by width alone. A repeated narrow
        /// top-level pair's re-walk inspects its own children, each a leaf, a memo answer, or a narrow
        /// leaf pair, so it is bounded by RetainedWidth² whatever lies below. That keeps the memo at
        /// zero entries for ordinary shallow collections while every deep or wide repetition is
        /// answered from it.</para>
        ///
        /// <para>CORRECTNESS (both walks; values are finite and acyclic). Leaf equality is an
        /// equivalence: <c>Decimal128.Equals</c> (NaN is one value; quantum and the sign of zero are
        /// ignored), ordinal strings, Booleans, and call-reference identity. Only pairs of one kind and
        /// count are ever recorded. (1) SOUND. A class skip happens only for a child pair (c, d) of the
        /// current level. Every OPEN recorded level is an ancestor (P, Q) on the walk's path, so c is a
        /// strict descendant of every open P and d of every open Q. Suppose every other recorded pair
        /// is truly equal: committed classes by induction over earlier walks, completed levels by
        /// induction over this one. Equal values have equal heights. A chain of unions from c to d
        /// that used an open link would have to enter its first open link at the Q end
        /// (h(Q) = h(c) &lt; h(every P)) and leave its last open link at the P end (h(P) = h(d)). Then
        /// h(c) &lt; h(P) = h(d) &lt; h(Q) = h(c), a contradiction. So every skip joins two truly
        /// equal values, and every level that completes, even in a walk that later returns false,
        /// is truly equal. (2) COMPLETE. A walk descends only along real path pairs, so on equal values
        /// it never meets a mismatch. If it returns true, the closure of its unions with the equal
        /// leaf pairs is a bisimulation, and bisimilar finite acyclic values are equal. Hence the
        /// verdict is exactly <see cref="ValueComparer"/>'s and Lean's <c>resultValueEq</c>. On
        /// values whose sharing differs, the units, and the work done before a mismatch is reached,
        /// may differ from an exact-pair memo's. The verdict never does. In one comparison whose two
        /// sides' sharing corresponds node to node, every class is one recorded pair, so the walk is
        /// exactly the exact-pair walk.</para>
        /// </summary>
        private bool EqualsInOperation(Result x, Result y, IReadOnlyList<Result> leftItems, IReadOnlyList<Result> rightItems)
        {
            var op = operation!;
            op.EnterWalk();
            var equal = EqualsInOperationWalk(op, x, y, leftItems, rightItems);
            op.ExitWalk();
            return equal;
        }

        private bool EqualsInOperationWalk(
            OperationMemo op, Result x, Result y, IReadOnlyList<Result> leftItems, IReadOnlyList<Result> rightItems)
        {
            // No walk is open between comparisons, so the committed classes and the unequal pairs
            // are completed knowledge.
            var classes = op.Classes;
            if (classes is not null && classes.Same(x, y))
                return true;
            if (op.UnequalPairs is { } known && known.Contains(new ReferencePair(x, y)))
                return false;

            observations?.RecordEqualityPairExpansion();

            // Allocated at the first descent, so a flat pair needs no frame stack at all.
            Stack<EqualityFrame>? suspended = null;
            // The current level's pair, whether it was recorded, and its tentative union (if any).
            // The top-level pair is never recorded during its own walk.
            var (leftNode, rightNode, recorded, union, next) = (x, y, false, ReferenceClasses.NoUnion, 0);

            while (true)
            {
                if (next >= leftItems.Count)
                {
                    // A singleton chain can finish thousands of frames without inspecting another
                    // child. Account for completion too, so that unwind remains cancellable.
                    op.Charge(observations);
                    // A level's tentative union is always the union of the level's own pair.
                    if (union != ReferenceClasses.NoUnion)
                        classes!.MarkCompleted(union, leftNode, rightNode);
                    if (suspended is not { Count: not 0 })
                    {
                        // EQUAL: every tentative union belongs to a completed level. A wide top-level
                        // pair is then recorded too, so a repetition is answered without a walk.
                        classes?.Commit();
                        if (leftItems.Count >= RetainedWidth)
                            (classes ??= op.Classes = new ReferenceClasses()).Union(x, y);
                        return true;
                    }

                    (leftNode, rightNode, leftItems, rightItems, next, recorded, union) = suspended.Pop();
                    continue;
                }

                var left = leftItems[next];
                var right = rightItems[next];
                next++;
                op.Charge(observations);

                if (ReferenceEquals(left, right)) continue;
                switch (InspectChildPair(op, observations, left, right, out var childLeft, out var childRight))
                {
                    case ChildPair.Equal:
                        continue;
                    case ChildPair.Unequal:
                        return Mismatch(op, leftNode, rightNode, leftItems.Count, recorded, suspended);
                }

                // One class: known equal (or, only through an invalid cyclic graph, an open ancestor,
                // skipped coinductively). A retained unequal pair is a mismatch.
                if (classes is not null && classes.Same(left, right))
                    continue;
                if (op.UnequalPairs is { } unequal && unequal.Contains(new ReferencePair(left, right)))
                    return Mismatch(op, leftNode, rightNode, leftItems.Count, recorded, suspended);

                // Recorded at its first descent (a nested pair narrower than RetainedWidth).
                if (!recorded && suspended is { Count: not 0 })
                {
                    union = (classes ??= op.Classes = new ReferenceClasses()).UnionTentatively(leftNode, rightNode);
                    recorded = true;
                }

                observations?.RecordEqualityPairExpansion();

                observations?.RecordEqualityFrameSuspension();
                (suspended ??= new Stack<EqualityFrame>()).Push(
                    new EqualityFrame(leftNode, rightNode, leftItems, rightItems, next, recorded, union));
                (leftNode, rightNode, leftItems, rightItems, next) = (left, right, childLeft, childRight, 0);

                // Recorded on entry when at least RetainedWidth wide.
                recorded = childLeft.Count >= RetainedWidth;
                union = recorded
                    ? (classes ??= op.Classes = new ReferenceClasses()).UnionTentatively(left, right)
                    : ReferenceClasses.NoUnion;
            }
        }

        /// <summary>
        /// The <c>false</c> of an operation walk that found a mismatch, after retaining it: the
        /// mismatching pair and every pair still open above it are UNEQUAL where retained (recorded,
        /// or at least <see cref="RetainedWidth"/> wide). The walk's tentative unions are then rolled
        /// back, keeping only those of COMPLETED levels: the open ones were assumptions this verdict
        /// refutes. Every frame is charged, so the unwind stays cancellable.
        /// </summary>
        private bool Mismatch(
            OperationMemo op, Result leftNode, Result rightNode, int count, bool recorded, Stack<EqualityFrame>? suspended)
        {
            op.Charge(observations);
            if (recorded || count >= RetainedWidth)
                (op.UnequalPairs ??= []).Add(new ReferencePair(leftNode, rightNode));
            if (suspended is not null)
            {
                foreach (var frame in suspended)
                {
                    op.Charge(observations);
                    if (frame.Recorded || frame.Left.Count >= RetainedWidth)
                        (op.UnequalPairs ??= []).Add(new ReferencePair(frame.LeftNode, frame.RightNode));
                }
            }

            op.Classes?.Rollback();
            return false;
        }

        /// <summary>
        /// The ONE evaluator comparison's walk (SEC-02-FU2, <see cref="SingleChargedEquals"/>) over a
        /// structure pair of one kind and count: exactly the verdict, inspection order, expanded pairs,
        /// and charged units of <see cref="EqualsInOperationWalk"/>, with only the state that one
        /// comparison can read.
        ///
        /// <para>RECORDED, NOT FINALIZED. The walk returns <c>false</c> at its first mismatch, and its
        /// memo dies with it, so it needs no verdicts, only equivalence classes of references
        /// (<see cref="CommittedReferenceClasses"/>, committed layer only). A pair whose two references share a
        /// class is skipped: known equal, or an open ancestor, which only an invalid cyclic graph
        /// allows and which is skipped coinductively. A pair is recorded (its two references united)
        /// once, at the same points as in the operation walk: when it is seeded (the moment it first
        /// descends into a nested pair) or entered (when at least <see cref="RetainedWidth"/> wide).
        /// No in-progress state, no finalization, no unequal verdict, and the top-level pair is never
        /// recorded. The memo is O(distinct nodes reached): two equal values with different internal
        /// sharing no longer cost |A|·|B| pairs (see the correctness note on
        /// <see cref="EqualsInOperation"/>).</para>
        ///
        /// <para>TAIL DESCENT WITH COUNTED COMPLETIONS. Since nothing is finalized, a parent whose last
        /// child is being descended into keeps no frame: its completion is added to the child's
        /// <c>levels</c>, the number of logical levels that complete when the current one does. A frame
        /// is kept only for a parent with children still to visit. Every completion and every level
        /// a mismatch abandons is still charged one unit through <see cref="OperationMemo.ChargeEach"/>,
        /// which emulates that many successive single-unit charges — so the unit total, every charge
        /// boundary, and every cancellation checkpoint fall exactly where the frame-per-level walk puts
        /// them, and a deep unwind can never complete without its checkpoints.</para>
        /// </summary>
        private static bool EqualsSingleWalk(
            OperationMemo op, ValueTraversalObservations? observations, IReadOnlyList<Result> leftItems, IReadOnlyList<Result> rightItems)
        {
            observations?.RecordEqualityPairExpansion();

            // Allocated at the first descent that leaves siblings behind, so a flat pair or a chain
            // descended through last children needs no frame stack at all.
            Stack<SingleFrame>? suspended = null;
            // The classes of recorded references: the walk needs no verdict, only whether a pair is
            // already known equal. Allocated at the first record.
            CommittedReferenceClasses? classes = null;
            // The current level's own pair, read only while the level is unsettled (not yet recorded);
            // the top-level pair is settled from the start, since it is never recorded.
            Result leftNode = null!, rightNode = null!;
            var (next, levels, settled) = (0, 1, true);

            while (true)
            {
                if (next >= leftItems.Count)
                {
                    op.ChargeEach(levels, observations);
                    if (suspended is not { Count: not 0 }) return true;
                    // A suspended level has descended, so it was recorded (or is the top level).
                    (leftItems, rightItems, next, levels) = suspended.Pop();
                    settled = true;
                    continue;
                }

                var left = leftItems[next];
                var right = rightItems[next];
                next++;
                op.Charge(observations);

                if (ReferenceEquals(left, right)) continue;
                switch (InspectChildPair(op, observations, left, right, out var childLeft, out var childRight))
                {
                    case ChildPair.Equal:
                        continue;
                    case ChildPair.Unequal:
                        return SingleMismatch(op, observations, levels, suspended);
                }

                // One class: known equal (or an open cyclic ancestor, skipped coinductively).
                if (classes is not null && classes.Same(left, right))
                    continue;

                if (!settled)
                {
                    (classes ??= new CommittedReferenceClasses()).Union(leftNode, rightNode);
                    settled = true;
                }

                observations?.RecordEqualityPairExpansion();

                if (next < leftItems.Count)
                {
                    observations?.RecordEqualityFrameSuspension();
                    (suspended ??= new Stack<SingleFrame>()).Push(new SingleFrame(leftItems, rightItems, next, levels));
                    levels = 1;
                }
                else
                {
                    levels++;
                }

                (leftNode, rightNode, leftItems, rightItems, next) = (left, right, childLeft, childRight, 0);
                settled = childLeft.Count >= RetainedWidth;
                if (settled)
                    (classes ??= new CommittedReferenceClasses()).Union(left, right);
            }
        }

        /// <summary>
        /// The <c>false</c> of the single-comparison walk: every logical level still open — the
        /// current one, the parents folded into it by tail descent, and every suspended frame's — is
        /// charged one unit, exactly as <see cref="Mismatch"/> charges one per frame, so a deep
        /// mismatch's propagation stays cancellable and finitely budgeted.
        /// </summary>
        private static bool SingleMismatch(
            OperationMemo op, ValueTraversalObservations? observations, int levels, Stack<SingleFrame>? suspended)
        {
            op.ChargeEach(levels, observations);
            if (suspended is not null)
            {
                foreach (var frame in suspended)
                    op.ChargeEach(frame.Levels, observations);
            }

            return false;
        }

        /// <summary>How a child pair of an operation walk stands after its O(1) inspection.</summary>
        private enum ChildPair : byte
        {
            Equal,
            Unequal,
            /// <summary>Two non-empty structures of one kind and count: the walk must descend.</summary>
            Structures,
        }

        /// <summary>
        /// The per-call walk's value semantics for one child pair, case for case, shared by both
        /// operation walks: leaves are decided here (a long string's payload charged), structures of
        /// different kinds or counts are unequal, empty ones equal, and only a non-empty structure
        /// pair of one kind and count returns <see cref="ChildPair.Structures"/> with its children.
        /// </summary>
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        private static ChildPair InspectChildPair(
            OperationMemo op, ValueTraversalObservations? observations, Result left, Result right,
            out IReadOnlyList<Result> childLeft, out IReadOnlyList<Result> childRight)
        {
            childLeft = childRight = [];
            switch (left, right)
            {
                case (Atom(var leftValue), Atom(var rightValue)):
                    return leftValue.Equals(rightValue) ? ChildPair.Equal : ChildPair.Unequal;

                case (Str(var leftValue), Str(var rightValue)):
                    return StringEqualsInOperation(op, left, right, leftValue, rightValue, observations) ? ChildPair.Equal : ChildPair.Unequal;

                case (Bool(var leftValue), Bool(var rightValue)):
                    return leftValue == rightValue ? ChildPair.Equal : ChildPair.Unequal;

                case (CallReference leftReference, CallReference rightReference):
                    return ReferenceEquals(leftReference.Plan, rightReference.Plan)
                        && leftReference.IsArgumentView == rightReference.IsArgumentView
                        ? ChildPair.Equal
                        : ChildPair.Unequal;

                case (SequenceValue(var leftItems), SequenceValue(var rightItems)):
                    (childLeft, childRight) = (leftItems, rightItems);
                    break;

                case (ListValue(var leftItems), ListValue(var rightItems)):
                    (childLeft, childRight) = (leftItems, rightItems);
                    break;

                // Different kinds, or a null slot.
                default:
                    return ChildPair.Unequal;
            }

            if (childLeft.Count != childRight.Count) return ChildPair.Unequal;
            return childLeft.Count == 0 ? ChildPair.Equal : ChildPair.Structures;
        }

        /// <summary>
        /// Ordinal string equality inside an operation walk (SEC-02-FU), with the payload charged:
        /// texts of different lengths are decided by the length check and two references to one text
        /// by identity, both free; two distinct equal-length texts are charged
        /// <c>length / </c><see cref="StringCharsPerUnit"/> units before the one native comparison. A
        /// verdict worth at least <see cref="RetainedWidth"/> units is retained by reference pair in
        /// the operation's own string-verdict dictionary (<see cref="OperationMemo.StringVerdicts"/>,
        /// apart from the structural memo since the SEC-02-FU2 mixed-value repair), so a repeated long
        /// comparison of the same two values is answered without re-reading them.
        /// </summary>
        private static bool StringEqualsInOperation(
            OperationMemo op, Result x, Result y, string left, string right, ValueTraversalObservations? observations)
        {
            if (left.Length != right.Length) return false;
            var units = left.Length / StringCharsPerUnit;
            if (units == 0 || ReferenceEquals(left, right))
                return StringComparer.Ordinal.Equals(left, right);

            var retained = units >= RetainedWidth;
            if (retained && op.StringVerdicts is { } verdicts && verdicts.TryGetValue(new ReferencePair(x, y), out var known))
                return known;

            op.Charge(units, observations);
            var equal = StringComparer.Ordinal.Equals(left, right);
            if (retained)
                (op.StringVerdicts ??= [])[new ReferencePair(x, y)] = equal;
            return equal;
        }

        /// <summary>
        /// The ordinal hash of a string value inside an operation walk (SEC-02-FU): the very int
        /// <c>HashCode.Add(text, StringComparer.Ordinal)</c> folds, charged
        /// <c>length / </c><see cref="StringCharsPerUnit"/> units before the native hash runs, and
        /// retained by reference for a string worth at least <see cref="RetainedWidth"/> units, so N
        /// references to one long string hash it once.
        /// </summary>
        private int StringHashInOperation(OperationMemo op, Result value, string text)
        {
            var units = text.Length / StringCharsPerUnit;
            if (units == 0)
                return StringComparer.Ordinal.GetHashCode(text);

            var retained = units >= RetainedWidth;
            if (retained && op.StringHashes is { } hashes && hashes.TryGetValue(value, out var known))
                return known;

            op.Charge(units, observations);
            var hash = StringComparer.Ordinal.GetHashCode(text);
            if (retained)
                (op.StringHashes ??= new Dictionary<Result, int>(ReferenceEqualityComparer.Instance))[value] = hash;
            return hash;
        }

        /// <summary>
        /// One suspended pair of an operation equality walk: whether the pair was recorded, and its
        /// tentative union (<see cref="ReferenceClasses.NoUnion"/> when none was made).
        /// </summary>
        private readonly record struct EqualityFrame(
            Result LeftNode,
            Result RightNode,
            IReadOnlyList<Result> Left,
            IReadOnlyList<Result> Right,
            int Next,
            bool Recorded,
            int Union);

        /// <summary>
        /// One suspended level of the single-comparison walk: a parent with children still to visit,
        /// and the logical levels (itself plus the parents folded into it by tail descent) that
        /// complete with it.
        /// </summary>
        private readonly record struct SingleFrame(
            IReadOnlyList<Result> Left,
            IReadOnlyList<Result> Right,
            int Next,
            int Levels);

        /// <summary>
        /// The operation comparer's hash walk over a non-empty structure, with exactly the per-call
        /// walk's bottom-up recipe (so every hash equals <see cref="ValueComparer"/>'s) and the
        /// retention rule of <see cref="EqualsInOperation"/>: a nested node is seeded at its first
        /// descent and stored at completion; a node that never descends is stored only when at
        /// least <see cref="RetainedWidth"/> wide; the top-level node by width alone.
        /// </summary>
        private int HashInOperation(Result obj, int tag, IReadOnlyList<Result> items)
        {
            var op = operation!;
            op.EnterWalk();
            var hash = HashInOperationWalk(op, obj, tag, items);
            op.ExitWalk();
            return hash;
        }

        private int HashInOperationWalk(OperationMemo op, Result obj, int tag, IReadOnlyList<Result> items)
        {
            var hashes = op.NodeHashes;
            if (hashes is not null && hashes.TryGetValue(obj, out var known))
                return known;

            var node = obj;
            var accumulator = new HashCode();
            accumulator.Add(tag);
            accumulator.Add(items.Count);
            var next = 0;
            var seeded = false;

            var suspended = new Stack<(Result Node, IReadOnlyList<Result> Items, int Next, HashCode Accumulator, bool Seeded)>();

            observations?.RecordHashStructureExpansion();

            while (true)
            {
                if (next >= items.Count)
                {
                    op.Charge(observations);
                    var nodeHash = accumulator.ToHashCode();
                    if (seeded || items.Count >= RetainedWidth)
                        (hashes ??= op.NodeHashes = new Dictionary<Result, int>(ReferenceEqualityComparer.Instance))[node] = nodeHash;
                    if (suspended.Count == 0)
                        return nodeHash;

                    (node, items, next, accumulator, seeded) = suspended.Pop();
                    accumulator.Add(nodeHash);
                    continue;
                }

                var child = items[next];
                next++;
                op.Charge(observations);

                int childTag;
                IReadOnlyList<Result> childItems;
                switch (child)
                {
                    // The per-call walk's leaf folding, token for token (a string's ordinal hash
                    // is the int HashCode.Add(text, comparer) would add, charged and memoized).
                    case Atom(var number):
                        accumulator.Add(AtomTag);
                        accumulator.Add(number);
                        continue;

                    case Str(var text):
                        accumulator.Add(StrTag);
                        accumulator.Add(StringHashInOperation(op, child, text));
                        continue;

                    case Bool(var flag):
                        accumulator.Add(BoolTag);
                        accumulator.Add(flag);
                        continue;

                    case CallReference reference:
                        accumulator.Add(CallReferenceTag);
                        accumulator.Add(RuntimeHelpers.GetHashCode(reference.Plan));
                        accumulator.Add(reference.IsArgumentView);
                        continue;

                    case SequenceValue(var sequenceItems):
                        (childTag, childItems) = (SequenceTag, sequenceItems);
                        break;

                    case ListValue(var listItems):
                        (childTag, childItems) = (ListTag, listItems);
                        break;

                    default:
                        continue;
                }

                if (childItems.Count == 0)
                {
                    accumulator.Add(EmptyStructureHash(childTag));
                    continue;
                }

                if (hashes is not null && hashes.TryGetValue(child, out var memoized))
                {
                    accumulator.Add(memoized);
                    continue;
                }

                if (!seeded && suspended.Count != 0)
                {
                    (hashes ??= op.NodeHashes = new Dictionary<Result, int>(ReferenceEqualityComparer.Instance))[node] = InProgressHash;
                    seeded = true;
                }

                observations?.RecordHashStructureExpansion();

                suspended.Push((node, items, next, accumulator, seeded));
                (node, items, next, seeded) = (child, childItems, 0, false);
                accumulator = new HashCode();
                accumulator.Add(childTag);
                accumulator.Add(childItems.Count);
            }
        }

        /// <summary>
        /// Retires an operation comparer at the normal end of its operation: charges the work units
        /// still pending below one charge block — so the run is charged for every unit regardless of
        /// how the walks split them — and drops the memos so no state outlives the operation.
        /// Returns the budget's refusal of that final charge, or <c>null</c>. A comparer whose walk
        /// ended by an exception must not be completed; it is simply discarded.
        /// </summary>
        internal EvalError? CompleteOperation()
        {
            if (operation is null)
                throw new InvalidOperationException("Only an operation comparer can be completed.");

            operation.EnterWalk();
            var error = operation.Flush(observations);
            operation.Release();
            operation.ExitWalk();
            return error;
        }

        /// <summary>
        /// The state of ONE operation comparer (SEC-02): the cross-call reference memos and the
        /// work-charging link to the owning run's budget. Created per evaluator operation and
        /// discarded with it — never static, never shared between operations, runs, or threads, and
        /// never attached to a <see cref="Result"/>. Equal structural knowledge and node hashes grow
        /// with the distinct nodes the walks actually reach. Unequal structural verdicts (at most one
        /// per frame unwound on a mismatch) and string verdicts still grow with the distinct inspected
        /// pairs. No memo grows with unfolded paths, and every entry follows charged work, so the
        /// step budget bounds the memo as well as the work.
        /// </summary>
        private sealed class OperationMemo(Evaluation.EvaluationBudget budget)
        {
            /// <summary>
            /// Equal knowledge: equivalence classes of references (committed, plus the running walk's
            /// tentative unions) (see <see cref="EqualsInOperation"/>).
            /// </summary>
            internal ReferenceClasses? Classes;

            /// <summary>Unequal structural verdicts by ordered reference pair.</summary>
            internal HashSet<ReferencePair>? UnequalPairs;

            /// <summary>Retained long-string verdicts by ordered reference pair (SEC-02-FU).</summary>
            internal Dictionary<ReferencePair, bool>? StringVerdicts;

            /// <summary>Completed structure hashes by reference, plus the open path of the running walk.</summary>
            internal Dictionary<Result, int>? NodeHashes;

            /// <summary>Ordinal text hashes of long string values by reference (SEC-02-FU).</summary>
            internal Dictionary<Result, int>? StringHashes;

            private int pendingUnits;
            private bool walking;
            private bool released;

            /// <summary>
            /// Starts one walk. A walk is never re-entered, and a walk that ended by an exception
            /// (cancellation or a refused charge) never ran <see cref="ExitWalk"/>: it may have left
            /// IN-PROGRESS entries that a later walk would misread as decided, so every later use
            /// fails loud instead.
            /// </summary>
            internal void EnterWalk()
            {
                if (walking || released)
                    throw new InvalidOperationException(
                        "A structural operation comparer cannot be used after its operation ended or a walk failed.");
                walking = true;
            }

            internal void ExitWalk() => walking = false;

            /// <summary>
            /// Counts one child inspection or expanded-structure completion and, every <see cref="UnitsPerCharge"/> units,
            /// charges them — which also observes host cancellation. A refused charge throws
            /// <see cref="Evaluation.StructuralWorkRefusedException"/> carrying the retained error.
            /// </summary>
            internal void Charge(ValueTraversalObservations? observations)
            {
                if (++pendingUnits < UnitsPerCharge)
                    return;
                if (Flush(observations) is { } error)
                    throw new Evaluation.StructuralWorkRefusedException(error);
            }

            /// <summary>
            /// Exactly <paramref name="count"/> successive <see cref="Charge(ValueTraversalObservations?)"/>
            /// calls (SEC-02-FU2): the same units, flushed at the same unit boundaries — so the same
            /// charges and cancellation checkpoints, in the same order — in O(count / UnitsPerCharge)
            /// steps. The single-comparison walk completes the levels it folded by tail descent here.
            /// </summary>
            internal void ChargeEach(int count, ValueTraversalObservations? observations)
            {
                while (count > 0)
                {
                    var taken = Math.Min(count, Math.Max(1, UnitsPerCharge - pendingUnits));
                    count -= taken;
                    pendingUnits += taken;
                    if (pendingUnits >= UnitsPerCharge && Flush(observations) is { } error)
                        throw new Evaluation.StructuralWorkRefusedException(error);
                }
            }

            /// <summary>
            /// Counts <paramref name="units"/> units of string payload at once (SEC-02-FU) and, once
            /// <see cref="UnitsPerCharge"/> are pending, charges them before the payload is read.
            /// </summary>
            internal void Charge(int units, ValueTraversalObservations? observations)
            {
                pendingUnits += units;
                if (pendingUnits < UnitsPerCharge)
                    return;
                if (Flush(observations) is { } error)
                    throw new Evaluation.StructuralWorkRefusedException(error);
            }

            internal EvalError? Flush(ValueTraversalObservations? observations)
            {
                var units = pendingUnits;
                if (units == 0)
                    return null;
                pendingUnits = 0;
                observations?.RecordStructuralWorkCharge(units);
                return budget.TryChargeStructuralWork(units);
            }

            internal void Release()
            {
                Classes = null;
                UnequalPairs = null;
                StringVerdicts = null;
                NodeHashes = null;
                StringHashes = null;
                released = true;
            }
        }

        /// <summary>
        /// Hash of a leaf value, or <c>false</c> when the value is a structure. Leaves contribute in
        /// place: they open no path, so nothing about them can expand exponentially.
        /// </summary>
        private static bool TryHashLeaf(Result value, out int hash)
        {
            var leaf = new HashCode();
            switch (value)
            {
                case Atom(var number):
                    leaf.Add(AtomTag);
                    leaf.Add(number);
                    hash = leaf.ToHashCode();
                    return true;

                case Str(var text):
                    leaf.Add(StrTag);
                    leaf.Add(text, StringComparer.Ordinal);
                    hash = leaf.ToHashCode();
                    return true;

                case Bool(var flag):
                    leaf.Add(BoolTag);
                    leaf.Add(flag);
                    hash = leaf.ToHashCode();
                    return true;

                case CallReference reference:
                    leaf.Add(CallReferenceTag);
                    leaf.Add(RuntimeHelpers.GetHashCode(reference.Plan));
                    leaf.Add(reference.IsArgumentView);
                    hash = leaf.ToHashCode();
                    return true;

                default:
                    hash = 0;
                    return false;
            }
        }

        /// <summary>Kind tag and ordered children of a structure value, or <c>false</c> for a leaf.</summary>
        private static bool TryOpenStructure(Result value, out int tag, out IReadOnlyList<Result> items)
        {
            switch (value)
            {
                case SequenceValue(var sequenceItems):
                    (tag, items) = (SequenceTag, sequenceItems);
                    return true;

                case ListValue(var listItems):
                    (tag, items) = (ListTag, listItems);
                    return true;

                default:
                    (tag, items) = (0, []);
                    return false;
            }
        }

        /// <summary>Hash of an empty structure: the fold with no children to mix in.</summary>
        private static int EmptyStructureHash(int tag)
        {
            var empty = new HashCode();
            empty.Add(tag);
            empty.Add(0);
            return empty.ToHashCode();
        }

        /// <summary>
        /// One ordered pair of <see cref="Result"/> OBJECT REFERENCES, the key of an operation memo's
        /// retained unequal pairs and string verdicts (equal knowledge is <see cref="ReferenceClasses"/>).
        /// Identity is deliberately <see cref="object.ReferenceEquals"/> plus
        /// <see cref="RuntimeHelpers.GetHashCode"/> on both sides — the same reference-identity
        /// discipline the AST preflight and the evaluator's caches use. Keying the memo on value
        /// equality or on the structural hash would re-enter the walks the memo exists to bound,
        /// and record equality on <see cref="Result"/> is not KatLang value equality either.
        /// </summary>
        private readonly struct ReferencePair : IEquatable<ReferencePair>
        {
            private readonly Result left;
            private readonly Result right;

            internal ReferencePair(Result left, Result right)
            {
                this.left = left;
                this.right = right;
            }

            public bool Equals(ReferencePair other)
                => ReferenceEquals(left, other.left) && ReferenceEquals(right, other.right);

            public override bool Equals(object? obj)
                => obj is ReferencePair other && Equals(other);

            public override int GetHashCode()
                => HashCode.Combine(RuntimeHelpers.GetHashCode(left), RuntimeHelpers.GetHashCode(right));
        }
    }
}
