using System.Numerics;
using System.Text;
using KatLang.Evaluation.Caching;
using KatLang.Rendering;

namespace KatLang;

/// <summary>
/// One result's display configuration, carried by its <see cref="RunResult"/> so every rendering
/// surface of that result reads the same values. It keeps the run's FOUR decimal-places inputs
/// apart, one per setting and origin: <see cref="SourceMinDecimalPlaces"/> and
/// <see cref="SourceMaxDecimalPlaces"/> are the program root's own <c>MinDecimalPlaces</c> and
/// <c>MaxDecimalPlaces</c> properties exactly as the engine evaluated and validated them
/// (<c>null</c> when the root declares none), and <see cref="HostMinDecimalPlaces"/> and
/// <see cref="HostMaxDecimalPlaces"/> are the host settings — <see cref="RunOptions.MinDecimalPlaces"/>
/// and <see cref="RunOptions.MaxDecimalPlaces"/>, or the pair
/// <see cref="RunResult.WithHostDecimalPlaces"/> re-applied (<c>null</c> for none);
/// <see cref="MaxDisplayLength"/> is the run's display-length bound. The EFFECTIVE pair,
/// <see cref="MinDecimalPlaces"/> and <see cref="MaxDecimalPlaces"/>, is never stored: every read
/// derives it from the four inputs through <see cref="KatLangEngine.CombineDecimalPlaces"/>, so
/// replacing the host settings cannot leave a stale composition behind. The source settings are
/// decided once per run; the host settings are the one part a host may re-apply to a completed
/// result.
/// </summary>
internal readonly record struct DisplayOptions(
    int? SourceMinDecimalPlaces,
    int? SourceMaxDecimalPlaces,
    int? HostMinDecimalPlaces,
    int? HostMaxDecimalPlaces,
    int MaxDisplayLength)
{
    public static DisplayOptions Default { get; } = Canonical(EvaluationLimits.MaxSupportedDisplayLength);

    /// <summary>The configuration with no decimal-places setting from any origin: canonical display.</summary>
    public static DisplayOptions Canonical(int maxDisplayLength) => new(null, null, null, null, maxDisplayLength);

    /// <summary>
    /// True when some origin supplies some decimal-places setting. With none, a number keeps its
    /// canonical display (its stored digits) and the decimal-places formatting is never entered.
    /// </summary>
    public bool HasDecimalPlaces
        => SourceMinDecimalPlaces.HasValue || SourceMaxDecimalPlaces.HasValue
            || HostMinDecimalPlaces.HasValue || HostMaxDecimalPlaces.HasValue;

    /// <summary>
    /// The effective minimum of displayed decimal places: the minimum of the present
    /// <c>MinDecimalPlaces</c> settings, or <c>null</c> when no origin sets one (nothing is padded)
    /// — the ONE composition law, <see cref="KatLangEngine.CombineDecimalPlaces"/>, applied on
    /// every read.
    /// </summary>
    public int? MinDecimalPlaces => KatLangEngine.CombineDecimalPlaces(SourceMinDecimalPlaces, HostMinDecimalPlaces);

    /// <summary>
    /// The effective maximum of displayed decimal places: the minimum of the present
    /// <c>MaxDecimalPlaces</c> settings, or <c>null</c> when no origin sets one (nothing is
    /// rounded) — the same ONE composition law, applied on every read.
    /// </summary>
    public int? MaxDecimalPlaces => KatLangEngine.CombineDecimalPlaces(SourceMaxDecimalPlaces, HostMaxDecimalPlaces);
}

/// <summary>
/// Bounded display sink. Rendering appends incrementally and checks BEFORE every append,
/// so the forbidden output is never constructed: the writer stops at the first append that
/// would cross the limit and reports it, rather than building an oversized string and
/// measuring it afterwards.
///
/// <para>Lengths are UTF-16 code units, matching <see cref="string.Length"/>, the source
/// span column model, and actual CLR string storage. EVERY append is charged its actual
/// length, including the platform newline between top-level rows, so the returned string
/// can never exceed the limit — an exact bound on the real output is worth more than a
/// canonical abstraction of it. The consequence is that a many-row rendering can cross the
/// boundary at a different row on a CRLF host (2 units per separator) than on an LF host
/// (1 unit); both return a complete bounded overflow indication rather than partial text.</para>
///
/// <para>The replacement marker is also bounded. The complete limit message is returned
/// when it fits; otherwise a complete one-character marker is returned when possible,
/// and a zero-length limit returns the empty string.</para>
/// </summary>
internal sealed class BoundedDisplayWriter(int limit) : ICapacityDisplaySink
{
    private readonly StringBuilder _builder = new();
    private long _charged;

    /// <summary>True once an append was refused; no further output is produced.</summary>
    public bool LimitExceeded { get; private set; }

    /// <summary>The display limit this writer enforces, in UTF-16 code units.</summary>
    public int Limit => limit;

    public long RemainingCapacity => LimitExceeded ? 0 : limit - _charged;

    /// <summary>The number of code units written so far; a <see cref="RewindTo"/> target.</summary>
    public long Checkpoint => _charged;

    /// <summary>
    /// Discards everything written after <paramref name="checkpoint"/> and clears
    /// a refusal recorded since then, so a formatter can re-render one row with a
    /// different layout. Nothing has been returned to a caller yet, so the
    /// all-or-nothing contract is unaffected.
    /// </summary>
    public void RewindTo(long checkpoint)
    {
        _builder.Length = (int)checkpoint;
        _charged = checkpoint;
        LimitExceeded = false;
    }

    public bool Append(string text)
    {
        if (!TryCharge(text.Length)) return false;
        _builder.Append(text);
        return true;
    }

    /// <summary>Appends text formatted into a buffer (a number's digits), charged its length.</summary>
    public bool Append(ReadOnlySpan<char> text)
    {
        if (!TryCharge(text.Length)) return false;
        _builder.Append(text);
        return true;
    }

    /// <summary>
    /// Appends a repeated character (formatter indentation), charged one unit
    /// per repetition like every other append — without materializing an
    /// intermediate string.
    /// </summary>
    public bool Append(char c, int count)
    {
        if (!TryCharge(count)) return false;
        _builder.Append(c, count);
        return true;
    }

    /// <summary>
    /// The one limit check every append makes BEFORE writing: charges <paramref name="length"/>
    /// when it fits, otherwise records the refusal, which then holds for every later append.
    /// Inlined: it runs once per separator, string, and number of every rendering.
    /// </summary>
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.AggressiveInlining)]
    private bool TryCharge(int length)
    {
        if (LimitExceeded) return false;
        if (length > limit - _charged)
        {
            LimitExceeded = true;
            return false;
        }

        _charged += length;
        return true;
    }

    /// <summary>Writes the platform newline between top-level rows, charged its actual length.</summary>
    public bool AppendRowSeparator() => Append(Environment.NewLine);

    public override string ToString() => _builder.ToString();
}

/// <summary>
/// Discriminated-union result of a KatLang parse+evaluate run.
/// Pattern-match on <see cref="Success"/>, <see cref="NoProgramOutput"/>,
/// <see cref="ParseFailure"/>, or <see cref="EvalFailure"/>.
/// A C# <c>closed</c> hierarchy: those four nested records are its only
/// variants, no other assembly can derive from it, and a switch EXPRESSION
/// naming all four is compiler-exhaustive with no catch-all arm (a switch
/// statement receives no such guarantee).
/// Instances are produced only by the engine. Their payloads are read-only: hosts cannot
/// manufacture or rewrite a result whose value, output rows, numeric-projection bound, and
/// display configuration describe different runs. The exposed AST is an advanced representation,
/// not a deeply immutable syntax snapshot.
/// </summary>
public closed record RunResult
{
    private RunResult() { }

    internal DisplayOptions DisplayOptions { get; init; } = DisplayOptions.Default;

    private readonly RuntimeStateSlot<PropertyObservations?> _propertyObservations;

    /// <summary>
    /// The root property values this run's ordinary evaluation published, in publication order,
    /// when <see cref="RunOptions.ObservePropertyValues"/> was set; otherwise <c>null</c>.
    /// <para>A <see cref="ParseFailure"/> never evaluated anything and is always <c>null</c>. With
    /// observation requested, a <see cref="Success"/>, a <see cref="NoProgramOutput"/>, and an
    /// <see cref="EvalFailure"/> carry a non-null snapshot, possibly empty; an
    /// <see cref="EvalFailure"/>'s snapshot holds what was published before the run failed, and the
    /// variant itself marks the run incomplete. Absence of a property from the snapshot is not
    /// proof that it was never calculated.</para>
    /// <para>The snapshot is ancillary host data, not part of the result's identity: it takes no part
    /// in this record's equality, hashing, or printing, and a <c>with</c> copy (including
    /// <see cref="WithHostDecimalPlaces"/>) shares it. Render an available value with
    /// <see cref="RenderPropertyValue"/>.</para>
    /// </summary>
    public PropertyObservations? PropertyObservations
    {
        get => _propertyObservations.Value;
        internal init => _propertyObservations = new(value);
    }

    /// <summary>
    /// The record printing of the public members declared here, written out so that
    /// <see cref="PropertyObservations"/>, like the other ancillary state, stays out of it.
    /// </summary>
    protected virtual bool PrintMembers(StringBuilder builder)
    {
        builder.Append("IsSuccess = ").Append(IsSuccess);
        builder.Append(", IsNoProgramOutput = ").Append(IsNoProgramOutput);
        builder.Append(", IsFailure = ").Append(IsFailure);
        return true;
    }

    /// <summary>True when the run succeeded.</summary>
    public bool IsSuccess => this is Success;

    /// <summary>True when the run completed without program output.</summary>
    public bool IsNoProgramOutput => this is NoProgramOutput;

    /// <summary>True when the run failed with parse or evaluation errors.</summary>
    public bool IsFailure => this is ParseFailure or EvalFailure;

    /// <summary>Parse and evaluation succeeded.</summary>
    public sealed record Success : RunResult
    {
        // Equality-transparent like the base's property-observation slot: the partition is
        // ancillary host data, never part of the result's identity. A slot still adds one step to
        // a synthesized hash combination and its public property one member to a synthesized
        // printing, so this record writes GetHashCode and PrintMembers out below.
        private readonly RuntimeStateSlot<IReadOnlyList<int>> _outputRowCounts;

        /// <summary>
        /// The one construction of a success. <paramref name="OutputRowCounts"/> is the completed
        /// partition of <see cref="OutputRows"/> over the rows of <paramref name="Root"/>'s output
        /// and is REQUIRED to be coherent: one entry per row of <c>Root.Output</c>, every entry at
        /// least zero, and a sum equal to the number of output rows the value presents for
        /// <paramref name="EmittedCount"/>. The array is handed over: it belongs to the published
        /// read-only view from here on and the caller must not keep, reuse or write it.
        /// <paramref name="HostAtomLimit"/> is the effective
        /// <see cref="EvaluationLimits.MaxCollectionItems"/> of the run that produced
        /// <paramref name="Value"/>: the bound <see cref="TryGetHostAtoms"/> enforces. No number
        /// of the value is read here: a success is constructed without flattening it.
        /// </summary>
        /// <exception cref="ArgumentException">The counts are not such a partition.</exception>
        /// <exception cref="ArgumentOutOfRangeException"><paramref name="HostAtomLimit"/> is zero or negative.</exception>
        internal Success(
            Algorithm.User Root,
            Result Value,
            int EmittedCount,
            int[] OutputRowCounts,
            int HostAtomLimit)
        {
            ArgumentNullException.ThrowIfNull(Root);
            ArgumentNullException.ThrowIfNull(Value);
            ArgumentNullException.ThrowIfNull(OutputRowCounts);
            ArgumentOutOfRangeException.ThrowIfNegativeOrZero(HostAtomLimit);
            RequireOutputRowPartition(OutputRowCounts, Root.Output.Count, RowCountOf(Value, EmittedCount));

            this.Root = Root;
            this.Value = Value;
            this.EmittedCount = EmittedCount;
            this.HostAtomLimit = HostAtomLimit;
            _outputRowCounts = new(SafeReadOnlyCollection.Over(OutputRowCounts));
        }

        /// <summary>The elaborated program.</summary>
        public Algorithm.User Root { get; }

        /// <summary>The complete structured result, including Booleans and strings.</summary>
        public Result Value { get; }

        /// <summary>
        /// Yields the structured payload: <see cref="Root"/> and <see cref="Value"/>. The flat
        /// numeric projection is not part of it; request it with <see cref="TryGetHostAtoms"/>.
        /// </summary>
        public void Deconstruct(out Algorithm.User Root, out Result Value)
            => (Root, Value) = (this.Root, this.Value);

        internal int EmittedCount { get; }

        /// <summary>
        /// The bound of <see cref="TryGetHostAtoms"/>: the effective
        /// <see cref="EvaluationLimits.MaxCollectionItems"/> the run enforced, so a limit the host
        /// lowered for the run also bounds the projection of its result. It is run configuration
        /// that decides a public answer of this result, like the display-length bound, and so takes
        /// part in equality and hashing; a <c>with</c> copy keeps it.
        /// </summary>
        internal int HostAtomLimit { get; }

        /// <summary>
        /// Requests the flat numeric projection of <see cref="Value"/>: its numbers in order,
        /// depth first and left to right through every sequence and list; strings and Booleans
        /// are omitted. A value that occurs several times contributes its numbers at every
        /// occurrence. The projection is lossy, so it is neither a display nor a serialization of
        /// the result; display uses <see cref="OutputRows"/>.
        /// <para><b>Bounded, and only on request.</b> A run never builds this list: a successful
        /// evaluation stays a <see cref="Success"/> whatever the size of its flattened value. The
        /// request is bounded by the effective <see cref="EvaluationLimits.MaxCollectionItems"/> of
        /// the run that produced this result, including a lower limit the host configured for that
        /// run. When the projection fits, the method returns <c>true</c> with the complete
        /// read-only list in <paramref name="atoms"/>, which is empty for a value without numbers.
        /// When it would hold more entries than the bound, the method returns <c>false</c> with no
        /// list, never a partial one, and <paramref name="error"/> describes the refusal: code
        /// <see cref="KatLangErrorCode.CollectionSizeLimitExceeded"/>,
        /// <see cref="KatLangError.IsResourceLimit"/> set, no span, a message naming this
        /// projection, and a <see cref="KatLangError.Source"/> whose
        /// <see cref="EvalError.CollectionSizeLimitExceeded"/> carries the limit and, as
        /// <c>Requested</c>, the limit plus one: the first entry that did not fit, a lower bound
        /// of the whole size. A refusal changes nothing: this result is still a success, and
        /// <see cref="Value"/>, <see cref="OutputRows"/> and every rendering stay available.</para>
        /// <para><b>Nothing is evaluated.</b> The method walks the completed value: it never runs
        /// the program again, invokes no host operation, draws no random value and charges no
        /// budget. Each call performs the walk and returns a new list; nothing is cached, so keep
        /// the list when it is needed more than once. The work is bounded for shared structures
        /// too: each distinct nested value is read once and its numbers are copied at its later
        /// occurrences.</para>
        /// <para><b>Cancellation.</b> <paramref name="cancellationToken"/> is the caller's own
        /// token for this request, independent of the tokens of the run. It is observed during the
        /// walk and once more when the walk completes. A cancelled request leaves this result
        /// unchanged, so a later request with another token succeeds or is refused as usual. The
        /// method reads only immutable data and is safe to call concurrently.</para>
        /// </summary>
        /// <param name="atoms">The complete projection when the method returns <c>true</c>; otherwise <c>null</c>.</param>
        /// <param name="error">The structured refusal when the method returns <c>false</c>; otherwise <c>null</c>.</param>
        /// <param name="cancellationToken">Cancels this request.</param>
        /// <returns><c>true</c> when the projection fits the bound.</returns>
        /// <exception cref="OperationCanceledException">
        /// <paramref name="cancellationToken"/> was cancelled during the walk or by its completion;
        /// the exception carries that token.
        /// </exception>
        public bool TryGetHostAtoms(
            [System.Diagnostics.CodeAnalysis.NotNullWhen(true)] out IReadOnlyList<Decimal128>? atoms,
            [System.Diagnostics.CodeAnalysis.NotNullWhen(false)] out KatLangError? error,
            CancellationToken cancellationToken = default)
        {
            // The collector reads each distinct structure's slots once. HostAtomLimit bounds
            // the numeric output, including the atoms replayed for shared children.
            var projected = Value.TryToHostAtoms(HostAtomLimit, out var collected, cancellationToken);
            cancellationToken.ThrowIfCancellationRequested();
            if (projected)
            {
                atoms = collected;
                error = null;
                return true;
            }

            atoms = null;
            error = KatLangEngine.HostAtomProjectionRefusal(HostAtomLimit);
            return false;
        }

        /// <summary>
        /// The separately produced top-level output rows, exactly as canonical
        /// display derives them. <see cref="Value"/> alone cannot represent the
        /// root-output boundary: a program emitting two rows (<c>A()</c>
        /// newline <c>B()</c>) and a program emitting one sequence value
        /// (<c>(A(), B())</c>) can produce the SAME structural <see cref="Value"/>
        /// — this view keeps them distinguishable. Zero rows means the program
        /// evaluated successfully with empty output (for example a spread
        /// contributing zero items); one row is the whole <see cref="Value"/>
        /// (an explicitly emitted empty string, empty sequence, or empty list
        /// each stay one visible row); several rows are the value's top-level
        /// items in emission order.
        ///
        /// <para>The view is read-only over finished values and is derived on
        /// access without caching: the multi-row case returns the value's
        /// existing backing list, the single-row case allocates one
        /// single-element wrapper, and the zero-row case returns an empty
        /// singleton.</para>
        ///
        /// <para>The evaluator's exact emitted-slot count is used here only as a
        /// zero/one/many discriminator. Each written top-level row contributes
        /// one row to this view — whatever produced its value: a literal, a
        /// property, a call, a selection (<c>A[i]</c>, <c>first</c>,
        /// <c>last</c>), or a completed <c>while</c>/<c>repeat</c>, all of
        /// which are value boundaries, so <c>Fibonacci(0, 1).repeat(10)</c>
        /// is the one row <c>(55, 89)</c> — while a spread row <c>E*</c>
        /// contributes the items it supplies, possibly none.
        /// <see cref="OutputRows"/> is authoritative for presentation.</para>
        ///
        /// <para>This flat list does not say which written root output row produced which entry;
        /// <see cref="OutputRowCounts"/> does, as one count per row of <see cref="Root"/>'s
        /// output.</para>
        /// </summary>
        public IReadOnlyList<Result> OutputRows => RowsOf(Value, EmittedCount);

        /// <summary>
        /// How many entries of <see cref="OutputRows"/> each written root output row produced: one
        /// entry per row of <see cref="Root"/>'s output (<see cref="Algorithm.User.Output"/>), in
        /// the same order, so its count equals that output's row count.
        /// <para><b>Partition.</b> Every entry is at least zero and the entries sum to the count of
        /// <see cref="OutputRows"/>. Row <c>i</c>'s values are the next <c>OutputRowCounts[i]</c>
        /// entries of <see cref="OutputRows"/>, in order, after those of the rows before it. A host
        /// that labels each value with the source row it came from walks the two lists together.</para>
        /// <para><b>Per row.</b> A row that is not a spread is one value boundary and produces
        /// exactly one entry, also when its value is an empty sequence, list or string. A spread
        /// row — an <see cref="Expr.SequenceSpread"/> in the elaborated root, which is a written
        /// <c>E*</c> and equally a call the front end wrapped because its declaration is marked
        /// <c>*</c>, with no star at the call site — produces the items it supplied, possibly
        /// none. Read the row kind from the elaborated <see cref="Root"/>, not from the source
        /// text. Should one supplied value ever be presented as several entries, all of them
        /// belong to the row that supplied it: the sum always equals the count of
        /// <see cref="OutputRows"/>.</para>
        /// <para><b>Always present.</b> Every success carries the completed partition, recorded
        /// while the run evaluated the root program's own output; nothing is evaluated again to
        /// produce it and no <see cref="RunOptions"/> setting selects it. The view is read-only and
        /// never hands out its storage. It is ancillary host data, not part of the result's
        /// identity: it takes no part in this record's equality, hashing, or printing, the
        /// deconstruction yields <see cref="Root"/> and <see cref="Value"/> only, and a
        /// <c>with</c> copy (including <see cref="RunResult.WithHostDecimalPlaces"/>) shares it.
        /// <see cref="NoProgramOutput"/>, <see cref="EvalFailure"/> and <see cref="ParseFailure"/>
        /// have no such member.</para>
        /// </summary>
        public IReadOnlyList<int> OutputRowCounts => _outputRowCounts.Value;

        /// <summary>
        /// The record printing of this variant: the base members, then <see cref="Root"/>,
        /// <see cref="Value"/> and <see cref="OutputRows"/>, in that order. It is written out so
        /// that the ancillary partition stays out of it and so that printing a result never
        /// requests its numeric projection (<see cref="TryGetHostAtoms"/>).
        /// </summary>
        protected override bool PrintMembers(StringBuilder builder)
        {
            if (base.PrintMembers(builder))
                builder.Append(", ");
            builder.Append("Root = ").Append(Root);
            builder.Append(", Value = ").Append(Value);
            builder.Append(", OutputRows = ").Append(OutputRows);
            return true;
        }

        /// <summary>
        /// The hash of this variant: the base hash combined, in declaration order, with
        /// <see cref="Root"/>, <see cref="Value"/>, the emitted count and the bound of
        /// <see cref="TryGetHostAtoms"/>. It is written out because a synthesized hash would add
        /// one combination step for the partition slot — the slot hashes to zero, but the step
        /// still multiplies everything before it. Equality stays synthesized, so the compiler
        /// still compares every structural field, and the slot compares equal to every other.
        /// Neither reads a number of the value's projection.
        /// </summary>
        public override int GetHashCode()
        {
            unchecked
            {
                var hash = base.GetHashCode();
                hash = hash * -1521134295 + EqualityComparer<Algorithm.User>.Default.GetHashCode(Root);
                hash = hash * -1521134295 + EqualityComparer<Result>.Default.GetHashCode(Value);
                hash = hash * -1521134295 + EqualityComparer<int>.Default.GetHashCode(EmittedCount);
                hash = hash * -1521134295 + EqualityComparer<int>.Default.GetHashCode(HostAtomLimit);
                return hash;
            }
        }
    }

    /// <summary>
    /// The row view of a value that emitted <paramref name="emittedCount"/> slots, shared by
    /// <see cref="Success.OutputRows"/> and <see cref="RenderPropertyValue"/>: zero rows, the one
    /// value, or its top-level items.
    /// </summary>
    private static IReadOnlyList<Result> RowsOf(Result value, int emittedCount) => emittedCount switch
    {
        0 => Array.Empty<Result>(),
        1 => SafeReadOnlyCollection.Over([value]),
        _ => value.ToItems(),
    };

    /// <summary>
    /// The number of rows <see cref="RowsOf"/> presents for the same arguments, by the same
    /// zero/one/many discriminator and without building the one-row view. It is what a
    /// <see cref="Success"/>'s <see cref="Success.OutputRowCounts"/> must sum to; the many case reads
    /// the count of the value's existing item list and enumerates nothing.
    /// </summary>
    internal static int RowCountOf(Result value, int emittedCount) => emittedCount switch
    {
        0 => 0,
        1 => 1,
        _ => value.ToItems().Count,
    };

    /// <summary>
    /// The coherence every <see cref="Success"/> is constructed with: <paramref name="counts"/> has
    /// one entry per root output row, no entry is negative, and the entries sum to the number of
    /// presented output rows. A violation is an internal construction error, never a program's.
    /// </summary>
    private static void RequireOutputRowPartition(int[] counts, int rootRowCount, int outputRowCount)
    {
        if (counts.Length != rootRowCount)
        {
            throw new ArgumentException(
                $"The output row counts have {counts.Length} entries for a root of {rootRowCount} output rows.",
                nameof(Success.OutputRowCounts));
        }

        long sum = 0;
        foreach (var count in counts)
        {
            if (count < 0)
                throw new ArgumentException("An output row count is negative.", nameof(Success.OutputRowCounts));
            sum += count;
        }

        if (sum != outputRowCount)
        {
            throw new ArgumentException(
                $"The output row counts sum to {sum} for {outputRowCount} output rows.",
                nameof(Success.OutputRowCounts));
        }
    }

    /// <summary>Parse and evaluation completed, but the top-level program did not define output.</summary>
    public sealed record NoProgramOutput : RunResult
    {
        internal NoProgramOutput(Algorithm.User Root, KatLangError Diagnostic)
            => (this.Root, this.Diagnostic) = (Root, Diagnostic);

        public Algorithm.User Root { get; }
        public KatLangError Diagnostic { get; }

        public void Deconstruct(out Algorithm.User Root, out KatLangError Diagnostic)
            => (Root, Diagnostic) = (this.Root, this.Diagnostic);

        internal const string DefaultMessage =
            "No output defined.\n" +
            "This program defines properties, but does not specify what to return.\n" +
            "Add an output expression, or use `()` if the empty sequence value was intended.";

        /// <summary>
        /// The human-readable explanation, <see cref="KatLangError.Message"/> of
        /// <see cref="Diagnostic"/>. Presentation text only: classify through
        /// <see cref="KatLangError.Code"/>, never by comparing this string.
        /// </summary>
        public string Message => Diagnostic.Message;
    }

    /// <summary>Parsing failed — no executable root was produced.</summary>
    public sealed record ParseFailure : RunResult
    {
        internal ParseFailure(IReadOnlyList<KatLangError> Errors) => this.Errors = Errors;

        /// <summary>
        /// The error-severity entries of the bounded front-end diagnostic list, in reporting order.
        /// An omitted error adds one unpositioned <see cref="KatLangErrorCode.DiagnosticCountExceeded"/>
        /// entry after the retained errors.
        /// </summary>
        public IReadOnlyList<KatLangError> Errors { get; }

        public void Deconstruct(out IReadOnlyList<KatLangError> Errors) => Errors = this.Errors;
    }

    /// <summary>Evaluation failed after a successful parse.</summary>
    public sealed record EvalFailure : RunResult
    {
        internal EvalFailure(Algorithm.User Root, IReadOnlyList<KatLangError> Errors)
            => (this.Root, this.Errors) = (Root, Errors);

        public Algorithm.User Root { get; }
        public IReadOnlyList<KatLangError> Errors { get; }

        public void Deconstruct(out Algorithm.User Root, out IReadOnlyList<KatLangError> Errors)
            => (Root, Errors) = (this.Root, this.Errors);
    }

    /// <summary>
    /// Returns a human-readable display string.
    /// On success: multiple top-level outputs are separated for readability;
    /// sequence values keep parentheses.
    /// On failure: newline-joined error messages.
    ///
    /// Rendering is strictly bounded (see <see cref="BoundedDisplayWriter"/>): the returned
    /// string never exceeds the effective <see cref="EvaluationLimits.MaxDisplayLength"/>.
    /// On overflow the partial rendering is discarded. The complete limit message is used
    /// when it fits, otherwise the complete <c>…</c> marker is used when one UTF-16 unit
    /// fits, otherwise the result is empty. Structured values and diagnostics are unchanged;
    /// truncated previews for editor UI belong in a separate, explicitly named API.
    ///
    /// <para>This is the <see cref="DisplayRendering.Text"/> projection of
    /// <see cref="RenderDisplay"/>. Overflow must be detected through that method's
    /// <see cref="DisplayRendering.LimitExceeded"/>, never by inspecting this string: a
    /// program whose legitimate output equals the limit message renders byte-identically.</para>
    /// </summary>
    public string ToDisplayString() => RenderDisplay().Text;

    /// <summary>
    /// Renders this result to bounded display text exactly like <see cref="ToDisplayString"/>
    /// and additionally reports, structurally, whether the rendering exceeded the effective
    /// <see cref="EvaluationLimits.MaxDisplayLength"/>. Overflow is a property of the
    /// RENDERING, not of the run: a <see cref="Success"/> stays a success with its structured
    /// <see cref="Success.Value"/> intact and only the requested text representation is
    /// unavailable, while diagnostics that do not fit the limit report the same condition for
    /// the failure variants. Every rendering surface derives its signal from the same bounded
    /// writer state, so <see cref="Formatting.OutputFormatter.RenderDisplay"/> agrees with this
    /// method for the canonical <c>exact</c> layout.
    /// </summary>
    public DisplayRendering RenderDisplay() => this switch
    {
        Success s => FormatSuccess(s),
        NoProgramOutput n => FormatText(n.Message, n.DisplayOptions.MaxDisplayLength),
        ParseFailure p => FormatErrors(p.Errors, p.DisplayOptions.MaxDisplayLength),
        EvalFailure e => FormatErrors(e.Errors, e.DisplayOptions.MaxDisplayLength),
    };

    /// <summary>
    /// Returns this completed run with <paramref name="min"/> and <paramref name="max"/> as its
    /// HOST decimal-places settings, without evaluating anything again: the one sanctioned
    /// re-application of display configuration to a finished result. A host whose display setting
    /// changes after a run — a playground's "decimal places" controls, for example — keeps the
    /// result and re-renders the one this method returns instead of running the program again.
    /// <para><b>Equivalence.</b> The returned result is what the same run would have returned with
    /// <see cref="RunOptions.MinDecimalPlaces"/> set to <paramref name="min"/>,
    /// <see cref="RunOptions.MaxDecimalPlaces"/> set to <paramref name="max"/> and every other
    /// option unchanged, through <see cref="KatLangEngine.Run(string, RunOptions?)"/> and
    /// <see cref="KatLangEngine.RunAsync(string, RunOptions?)"/> alike: it renders identically —
    /// through <see cref="ToDisplayString"/>, <see cref="RenderDisplay"/>, and every
    /// <see cref="Formatting.OutputFormatter"/>, built-in or custom, under any
    /// <see cref="Formatting.OutputFormattingOptions"/>, overflow
    /// (<see cref="DisplayRendering.LimitExceeded"/>) included. It holds because the host settings
    /// take no part in evaluation — they are never evaluated, use no budget, draw no random value,
    /// invoke no host operation, and add no cancellation checkpoint — so both runs evaluate
    /// identically wherever evaluation is reproducible (an unseeded random draw or a
    /// nondeterministic host operation can differ between any two runs, whatever their display
    /// settings).</para>
    /// <para><b>Per variant.</b> A <see cref="Success"/> returns a NEW <see cref="Success"/> that
    /// shares this one's <see cref="Success.Root"/>, <see cref="Success.Value"/> and output rows
    /// (<see cref="Success.OutputRows"/>, <see cref="Success.OutputRowCounts"/>), keeps the bound
    /// of <see cref="Success.TryGetHostAtoms"/>, and differs
    /// only in its host settings — and so in its effective pair. Its source settings — the program
    /// root's own <c>MinDecimalPlaces</c> and <c>MaxDecimalPlaces</c>, exactly as the run evaluated
    /// and validated them — and its display-length bound are kept. BOTH host settings are
    /// REPLACED rather than composed with the previous ones, so chained calls keep only the last,
    /// a <c>null</c> removes that host setting, and re-applying the pair a result was produced with
    /// changes nothing. When the new effective minimum exceeds the new effective maximum — the
    /// program declares only <c>MinDecimalPlaces = 4</c> and <paramref name="max"/> is <c>2</c>,
    /// for example — the result is the <see cref="EvalFailure"/> that run would have returned
    /// (<see cref="KatLangErrorCode.IllegalInEval"/>, positioned at the program's declaration),
    /// carrying this run's root and property observations; the conflict is never repaired by
    /// clamping, swapping, or dropping a value. A <see cref="NoProgramOutput"/>,
    /// <see cref="ParseFailure"/>, or <see cref="EvalFailure"/> renders independently of every
    /// display setting, so it is returned unchanged as this same instance — including the
    /// <see cref="EvalFailure"/> of an invalid root setting, which no host setting excuses.</para>
    /// <para><b>Re-apply from the original success.</b> Because a conflicting pair yields an
    /// <see cref="EvalFailure"/>, which every later call returns unchanged, a host keeps the
    /// <see cref="Success"/> its run returned and applies each new pair to THAT result — never to
    /// the result of an earlier re-application.</para>
    /// <para><b>Purity.</b> Nothing is evaluated, charged, drawn, invoked, or observed for
    /// cancellation, no numeric projection is requested, and this result is never modified, so
    /// the method is safe to call concurrently on a shared result.</para>
    /// </summary>
    /// <param name="min">
    /// The host minimum of displayed decimal places, from <c>0</c> through
    /// <see cref="RunOptions.DecimalPlacesLimit"/>, or <c>null</c> for no host minimum, which never
    /// means zero places. Validated exactly like <see cref="RunOptions.MinDecimalPlaces"/>.
    /// </param>
    /// <param name="max">
    /// The host maximum of displayed decimal places, from <c>0</c> through
    /// <see cref="RunOptions.DecimalPlacesLimit"/>, or <c>null</c> for no host maximum. Validated
    /// exactly like <see cref="RunOptions.MaxDecimalPlaces"/>.
    /// </param>
    /// <returns>
    /// For a <see cref="Success"/>: a new <see cref="Success"/> carrying the given host settings,
    /// or the <see cref="EvalFailure"/> of a conflicting effective pair. This same instance for
    /// every other variant.
    /// </returns>
    /// <exception cref="ArgumentOutOfRangeException">
    /// <paramref name="min"/> or <paramref name="max"/> is negative or greater than
    /// <see cref="RunOptions.DecimalPlacesLimit"/> — rejected, never clamped, for every variant.
    /// </exception>
    /// <exception cref="ArgumentException">
    /// <paramref name="min"/> exceeds <paramref name="max"/> — the host's own pair is inconsistent,
    /// exactly the configuration a run rejects before parsing; rejected for every variant.
    /// </exception>
    public RunResult WithHostDecimalPlaces(int? min, int? max)
    {
        RunOptions.ThrowIfDecimalPlacesOutOfRange(min, nameof(min));
        RunOptions.ThrowIfDecimalPlacesOutOfRange(max, nameof(max));
        RunOptions.ThrowIfHostDecimalPlacesConflict(min, max, nameof(min));

        // Compiler-exhaustive over the closed hierarchy: a new variant must decide here whether
        // its rendering depends on the host settings.
        return this switch
        {
            Success success => KatLangEngine.ReapplyHostDecimalPlaces(success, min, max),
            NoProgramOutput or ParseFailure or EvalFailure => this,
        };
    }

    /// <summary>
    /// Renders an available observed property value (<see cref="PropertyObservations"/>) to bounded
    /// display text with the property's OWN value boundary — exactly as a program whose output is the
    /// property's body would display: one row per emitted slot
    /// (<see cref="PropertyValueObservation.EmittedCount"/>; <c>P = 1, 2</c> is two rows, whereas the
    /// output row <c>P</c> reads it as one sequence value), the canonical value text, this result's
    /// effective decimal places, and its display-length bound with the same overflow response as
    /// <see cref="RenderDisplay"/>. Only a <see cref="Success"/> carries decimal-places settings —
    /// the program's own <c>MinDecimalPlaces</c> and <c>MaxDecimalPlaces</c>, each composed with the
    /// host setting of the same name — so the values of a
    /// <see cref="NoProgramOutput"/> or <see cref="EvalFailure"/> render at canonical full precision.
    /// Presentation only: nothing is evaluated, charged, or observed for cancellation.
    /// </summary>
    /// <param name="observation">An observation whose <see cref="PropertyValueObservation.Status"/> is
    /// <see cref="PropertyValueStatus.Available"/>, normally one of this result's own.</param>
    /// <exception cref="ArgumentNullException"><paramref name="observation"/> is null.</exception>
    /// <exception cref="ArgumentException">The observation's value is withheld.</exception>
    public DisplayRendering RenderPropertyValue(PropertyValueObservation observation)
    {
        ArgumentNullException.ThrowIfNull(observation);
        if (observation.Value is not { } value)
        {
            throw new ArgumentException(
                $"The value of property '{observation.Name}' is withheld and cannot be displayed.",
                nameof(observation));
        }

        var writer = new BoundedDisplayWriter(DisplayOptions.MaxDisplayLength);
        AppendSuccessRows(RowsOf(value, observation.EmittedCount), DisplayOptions, writer);
        return Finish(writer, DisplayOptions.MaxDisplayLength);
    }

    private static DisplayRendering FormatSuccess(Success success)
    {
        var writer = new BoundedDisplayWriter(success.DisplayOptions.MaxDisplayLength);
        AppendSuccessRows(success.OutputRows, success.DisplayOptions, writer);
        return Finish(writer, success.DisplayOptions.MaxDisplayLength);
    }

    /// <summary>
    /// Canonical success rendering shared byte-for-byte by
    /// <see cref="ToDisplayString"/> and the <c>exact</c> output formatter
    /// (the <c>exact</c> output formatter): platform-newline row
    /// separators over <see cref="Success.OutputRows"/>, each row in canonical
    /// inline form.
    /// </summary>
    internal static bool AppendSuccessRows(
        IReadOnlyList<Result> rows,
        DisplayOptions displayOptions,
        BoundedDisplayWriter writer)
    {
        // The rows' walks share one continuation stack.
        Stack<ValueTextRenderer.SuspendedStructure>? suspended = null;
        for (var i = 0; i < rows.Count; i++)
        {
            if (i > 0 && !writer.AppendRowSeparator()) return false;
            if (!AppendValue(rows[i], displayOptions, writer, ref suspended)) return false;
        }

        return true;
    }

    /// <summary>
    /// Errors are rendered through the same configured bounded writer.
    /// The structured diagnostics are never dropped or rewritten to fit — only the final
    /// public rendering surface is bounded. Shared with every output formatter,
    /// so failures render identically regardless of the selected formatter.
    /// </summary>
    internal static DisplayRendering FormatErrors(IReadOnlyList<KatLangError> errors, int limit)
    {
        var writer = new BoundedDisplayWriter(limit);

        for (var i = 0; i < errors.Count; i++)
        {
            if (i > 0 && !writer.AppendRowSeparator()) break;
            if (!writer.Append(errors[i].ToString())) break;
        }

        return Finish(writer, limit);
    }

    internal static DisplayRendering FormatText(string text, int limit)
    {
        var writer = new BoundedDisplayWriter(limit);
        writer.Append(text);
        return Finish(writer, limit);
    }

    /// <summary>
    /// Completes one bounded rendering. The writer's refusal state is the ONE place display
    /// overflow becomes known, and it is surfaced here structurally — as the
    /// <see cref="KatLangError"/> projected from <see cref="EvalError.DisplayLengthLimitExceeded"/>
    /// for the limit actually enforced — beside the established bounded text, so no rendering
    /// surface has to rediscover the condition from the text it returns.
    /// </summary>
    internal static DisplayRendering Finish(BoundedDisplayWriter writer, int limit)
    {
        if (!writer.LimitExceeded)
            return new DisplayRendering(writer.ToString(), limitError: null);

        var limitError = KatLangError.FromEvalError(new EvalError.DisplayLengthLimitExceeded(limit));
        var message = limitError.Message;
        if (message.Length <= limit)
            return new DisplayRendering(message, limitError);

        const string marker = "…";
        return new DisplayRendering(marker.Length <= limit ? marker : string.Empty, limitError);
    }

    /// <summary>
    /// Appends one value's canonical display form. The implementation is the
    /// shared formatter-neutral iterative renderer
    /// (<see cref="ValueTextRenderer.AppendValue(Result, DisplayOptions, IStringTextPolicy, IDisplaySink)"/>) with the raw string
    /// strategy. Presentation formatters reuse the renderer by supplying their
    /// own string-leaf policy; canonical display has no dependency on formatter
    /// types or options. See the depth/breadth traversal note on
    /// <see cref="Result"/>.
    /// </summary>
    internal static bool AppendValue(Result value, DisplayOptions displayOptions, BoundedDisplayWriter writer)
        => ValueTextRenderer.AppendValue(value, displayOptions, RawStringTextPolicy.Instance, writer);

    /// <summary>
    /// Appends one value's canonical display form with a continuation stack the caller keeps
    /// across walks (<see cref="ValueTextRenderer.AppendValue(Result, DisplayOptions, IStringTextPolicy, IDisplaySink, ref Stack{ValueTextRenderer.SuspendedStructure})"/>).
    /// </summary>
    internal static bool AppendValue(
        Result value,
        DisplayOptions displayOptions,
        BoundedDisplayWriter writer,
        ref Stack<ValueTextRenderer.SuspendedStructure>? suspended)
        => ValueTextRenderer.AppendValue(value, displayOptions, RawStringTextPolicy.Instance, writer, ref suspended);
}

/// <summary>
/// The primary entry point for embedding KatLang: parse, elaborate, and evaluate source text
/// in one call and receive a structured <see cref="RunResult"/>.
/// <code>
/// var result = KatLangEngine.Run("1 + 2");
/// if (result is RunResult.Success success)
///     Console.WriteLine(success.ToDisplayString()); // 3
/// </code>
/// <para>Everything a run can be configured with — resource limits, cancellation, host
/// operations, module loading, a random seed, and the host decimal-places settings — is supplied
/// per run through one <see cref="RunOptions"/> object. <see cref="RunAsync"/> is the
/// asynchronous counterpart and the entry point for module loading and asynchronous host
/// operations; <see cref="EvaluateToAtoms"/> is a numeric-only convenience.</para>
/// <para>Two lower layers are public for advanced hosts: <see cref="Parser"/> runs the same
/// complete front end without evaluating (validation and editor tooling), and
/// <see cref="Evaluator"/> evaluates a host-built <see cref="Expr"/> exactly as supplied —
/// without parsing, module loading, front-end elaboration, or the engine's reading of the
/// program root's <c>MinDecimalPlaces</c> and <c>MaxDecimalPlaces</c> presentation settings — so
/// it is not a source runner.</para>
/// </summary>
public static class KatLangEngine
{
    private const string MinDecimalPlacesPropertyName = "MinDecimalPlaces";
    private const string MaxDecimalPlacesPropertyName = "MaxDecimalPlaces";

    /// <summary>
    /// The program root's own properties the engine reads after a successful output, in READ
    /// ORDER: the minimum first, then the maximum. Never mutated.
    /// </summary>
    private static readonly string[] DecimalPlacesPropertyNames =
        [MinDecimalPlacesPropertyName, MaxDecimalPlacesPropertyName];

    /// <summary>
    /// Parse and evaluate KatLang source code, returning a unified <see cref="RunResult"/>.
    /// <see cref="RunOptions.SourceProcessingCancellationToken"/> applies through front-end source
    /// processing only; evaluation is governed separately by
    /// <see cref="RunOptions.EvaluationLimits"/> and cooperatively cancelled by
    /// <see cref="RunOptions.EvaluationCancellationToken"/>.
    /// <para>Source loading is ASYNC-ONLY: a configuration with
    /// <see cref="RunOptions.DownloadCode"/> selects <see cref="RunAsync"/>, where module
    /// downloads are awaited. This synchronous entry point serves downloader-less
    /// configurations — parsing, elaboration, and evaluation are CPU work — and <c>load</c>
    /// syntax without a downloader keeps its established rejection diagnostic.</para>
    /// </summary>
    /// <exception cref="OperationCanceledException">
    /// The configured source-processing token was cancelled during front-end processing,
    /// or the configured evaluation token was cancelled before or during evaluation or the
    /// projection of its outcome (the bounded near-miss suggestions a failure renders, and one
    /// last check before a success is returned); the exception carries that token.
    /// Cancellation is never converted into a <see cref="RunResult"/>. A run builds no flat
    /// numeric list, so the walk of <see cref="RunResult.Success.TryGetHostAtoms"/> observes the
    /// token of its own caller instead.
    /// </exception>
    /// <exception cref="ArgumentNullException"><paramref name="source"/> is null.</exception>
    /// <exception cref="ArgumentException">
    /// <see cref="RunOptions.AllowedHosts"/> contains a null, empty, or whitespace-only entry,
    /// <see cref="RunOptions.AllowAnyHost"/> is set together with <see cref="RunOptions.AllowedHosts"/>, or
    /// <see cref="RunOptions.MinDecimalPlaces"/> exceeds <see cref="RunOptions.MaxDecimalPlaces"/>
    /// (the host's own pair is inconsistent; thrown before any parsing or evaluation, never
    /// reported as a source diagnostic).
    /// </exception>
    /// <exception cref="InvalidOperationException">
    /// <see cref="RunOptions.HostOperations"/> contains an ASYNCHRONOUS operation, or
    /// <see cref="RunOptions.DownloadCode"/> is configured — either way this synchronous
    /// entry point would have to suspend, which it cannot do; use
    /// <see cref="RunAsync"/>. Thrown before any parsing or evaluation.
    /// </exception>
    /// <remarks>
    /// A KatLang program's own failures — syntax and elaboration errors, failed
    /// <c>load</c>s (a faulting or cancelled downloader included), evaluation errors, and
    /// resource limits — are never thrown: they are structured <see cref="RunResult"/>
    /// variants. Only host misuse (the arguments and configuration above), host
    /// cancellation, and exceptions thrown by <see cref="HostOperation"/> delegates escape
    /// as CLR exceptions. The engine keeps no state between calls, so it may be called
    /// concurrently, also with one shared <see cref="RunOptions"/> instance; host-supplied
    /// delegates (<see cref="RunOptions.DownloadCode"/>, host operations) must then tolerate
    /// concurrent invocation themselves.
    /// </remarks>
    public static RunResult Run(string source, RunOptions? options = null)
    {
        ArgumentNullException.ThrowIfNull(source);
        RequireConsistentHostDecimalPlaces(options);
        var hostOperations = options?.HostOperations;
        // Fail fast on a configuration this synchronous entry point can never honor:
        // an asynchronous host operation completes only by suspending evaluation.
        // (A configured DownloadCode is rejected just below by the synchronous
        // front-end pipeline, before parsing, for the same reason.)
        if (hostOperations?.ContainsAsynchronousOperations == true)
        {
            throw new InvalidOperationException(
                "RunOptions.HostOperations contains an asynchronous operation; use KatLangEngine.RunAsync " +
                "(or an async convenience entry point), or configure only synchronous host operations.");
        }

        var limits = options?.EvaluationLimits ?? EvaluationLimits.Default;
        var evaluationCancellationToken = options?.EvaluationCancellationToken ?? default;
        var diagnosticDisplayOptions = DisplayOptions.Canonical(limits.EffectiveMaxDisplayLength);
        var frontEndResult = FrontEndPipeline.Process(source, options);

        if (frontEndResult.HasErrors)
        {
            return FrontEndFailureResult(frontEndResult, diagnosticDisplayOptions);
        }

        // The evaluation token is observed once the front end has succeeded (a front-end
        // failure wins over a cancelled evaluation token) and before any run setup — the same
        // point as in RunAsync. The evaluator's synchronous preparation would observe it next
        // anyway, before any tree work, so here this only skips the run setup below.
        evaluationCancellationToken.ThrowIfCancellationRequested();

        var observationSink = CreateObservationSink(frontEndResult, options);
        var zeroArgPropertyResultCache = new RunScopedZeroArgPropertyResultCache(observationSink, collectStatistics: false);

        // One budget for the whole run: the program output and the root's own
        // MinDecimalPlaces and MaxDecimalPlaces properties (the source decimal-places
        // settings) are evaluated under the same run-scoped budget, so none can reset or
        // escape another's accounting — and they share the run's one random stream
        // (RunOptions.RandomSeed), its zero-argument property cache and its cancellation
        // token. The whole output must pass export before the automatic reads of
        // MinDecimalPlaces and then MaxDecimalPlaces. Each read includes materialization
        // and stops on failure. Both reads precede property export and numeric validation.
        // The reads happen whatever the host settings are:
        // RunOptions.MinDecimalPlaces and RunOptions.MaxDecimalPlaces take no part in
        // evaluation and are consumed afterwards, each composed with the source setting of
        // the same name by their minimum (ProjectEvaluationOutcome → ResolveDisplayOptions
        // → CombineDecimalPlaces).
        var evalResult = Evaluator.RunCountedWithTopLevelProperties(
            new Expr.AlgorithmExpr(frontEndResult.ElaboratedRoot),
            DecimalPlacesPropertyNames,
            zeroArgPropertyResultCache,
            options?.EvaluationLimits,
            hostOperations,
            options?.RandomSeed,
            cancellationToken: evaluationCancellationToken);

        return AttachPropertyObservations(
            ProjectEvaluationOutcome(
                frontEndResult,
                evalResult,
                limits,
                options?.MinDecimalPlaces,
                options?.MaxDecimalPlaces,
                diagnosticDisplayOptions,
                options?.TraversalObservations,
                evaluationCancellationToken),
            observationSink);
    }

    /// <summary>
    /// Asynchronous counterpart of <see cref="Run(string, RunOptions?)"/> with identical
    /// result and error projection semantics — and the canonical entry point for source
    /// that loads modules.
    /// <para>An error lexing or parsing the root prevents all module requests, as in
    /// <see cref="Parser.ParseAsync"/>. Warnings alone permit loading. A later module failure
    /// does not suppress independent requests.</para>
    ///
    /// <para>Parsing and front-end elaboration remain SYNCHRONOUS CPU work; module
    /// acquisition is ASYNC-ONLY. With <see cref="RunOptions.DownloadCode"/> configured,
    /// each module download is awaited where its <c>load</c> is elaborated — an incomplete
    /// download genuinely suspends source processing and resumes it at the same point,
    /// governed as before by <see cref="RunOptions.SourceProcessingCancellationToken"/> and
    /// <see cref="RunOptions.SourceProcessingLimits"/>. Evaluation then goes through the
    /// evaluator's async surface, where an incomplete asynchronous
    /// <see cref="RunOptions.HostOperations"/> awaitable suspends and resumes the run the
    /// same way (see <see cref="HostOperation"/> for the full contract), and so does the
    /// module download of a clause branch whose modules load on demand when evaluation
    /// selects that branch; one run can suspend during both source processing and
    /// evaluation. When nothing actually suspends (no downloader, a synchronously-completing
    /// downloader, no asynchronous host operation), the whole run completes synchronously
    /// on the calling thread: this method never schedules work onto another thread and
    /// never yields artificially — thread placement and scheduling remain the host's (and
    /// the downloader's awaitable's) responsibility. The one exception is the stack hop of
    /// the async twin path described next, which a deep recursion or a caller that has
    /// suppressed execution-context flow causes.</para>
    ///
    /// <para>A configuration with an asynchronous <see cref="RunOptions.HostOperations"/>
    /// operation evaluates through the async twin path — even when the program never calls
    /// that operation — and so does a program with a clause branch whose modules load on
    /// demand (a deferred module region), even when that branch is never selected. When a
    /// deeply recursive program on that path outgrows the current thread's stack, evaluation
    /// continues on a fresh thread-pool stack (a stack hop) instead of stopping, and the
    /// returned task then completes asynchronously; invocation recursion is bounded by
    /// <see cref="EvaluationLimits.MaxDepth"/> and can go deeper than
    /// <see cref="Run(string, RunOptions?)"/>, which may report
    /// <see cref="KatLangErrorCode.EvaluationStackExhausted"/> there. Recursion routed through
    /// <c>while</c>/<c>repeat</c> steps charges no depth and continues on fresh stacks.
    /// Each running loop retains heap state, and <see cref="EvaluationLimits.MaxLoopNesting"/>
    /// bounds how many run at once: one loop more ends the run with
    /// <see cref="KatLangErrorCode.EvaluationLoopNestingExceeded"/>. A finite
    /// <see cref="EvaluationLimits.MaxSteps"/> bounds the rounds executed, and host cancellation
    /// can stop the run. Synchronous helpers the
    /// twin path shares with the synchronous evaluator keep that structured backstop, so a
    /// twin run can still stop with it, possibly at a shallower depth than the synchronous
    /// run. Where the backstop fires depends on the host and the route, never on which
    /// <see cref="RunOptions.EvaluationLimits"/> are configured (see
    /// <see cref="EvaluationLimits.MaxDepth"/>); both outcomes are ordinary resource-limit
    /// failures, never a process crash. A host that blocks on the returned task from a
    /// single-threaded context relies on the thread pool for a hop; where there are no
    /// worker threads (browser WebAssembly), await the task instead of blocking on it.</para>
    ///
    /// <para><b>Suppressed execution-context flow.</b> A caller may start this method inside
    /// <see cref="ExecutionContext.SuppressFlow"/>. On the async twin path, a supplied computation
    /// or invocation preparation entered while flow is suppressed continues on the thread pool.
    /// Its cycle tracking follows it across awaits, so a cyclic demand still reports
    /// <see cref="KatLangErrorCode.DemandCycle"/>. Host operations reached there run without the
    /// caller's ambient state (such as culture or tracing context), even if their own awaitables
    /// complete synchronously.</para>
    /// </summary>
    /// <exception cref="OperationCanceledException">
    /// Same cancellation contract as <see cref="Run(string, RunOptions?)"/>. Compiling a deferred
    /// branch during evaluation also observes <see cref="RunOptions.SourceProcessingCancellationToken"/>.
    /// Cancellation observed there carries the source token, including when the evaluation token is live.
    /// </exception>
    /// <exception cref="ArgumentNullException"><paramref name="source"/> is null.</exception>
    /// <exception cref="ArgumentException">
    /// <see cref="RunOptions.AllowedHosts"/> contains a null, empty, or whitespace-only entry,
    /// <see cref="RunOptions.AllowAnyHost"/> is set together with <see cref="RunOptions.AllowedHosts"/>, or
    /// <see cref="RunOptions.MinDecimalPlaces"/> exceeds <see cref="RunOptions.MaxDecimalPlaces"/>.
    /// </exception>
    /// <remarks>
    /// Program failures are structured <see cref="RunResult"/> variants exactly as for
    /// <see cref="Run(string, RunOptions?)"/>. Every exception of this method — argument
    /// and configuration validation, cancellation, and host-operation exceptions alike — is
    /// delivered through the returned task, never thrown by the call itself.
    /// </remarks>
    public static async Task<RunResult> RunAsync(string source, RunOptions? options = null)
    {
        // MIRROR OF Run(string, RunOptions?) — keep in lock-step; only front-end module
        // acquisition and the evaluation calls are awaited, through the async front-end
        // pipeline and the evaluator's async entry points.
        ArgumentNullException.ThrowIfNull(source);
        RequireConsistentHostDecimalPlaces(options);
        var hostOperations = options?.HostOperations;
        var limits = options?.EvaluationLimits ?? EvaluationLimits.Default;
        var evaluationCancellationToken = options?.EvaluationCancellationToken ?? default;
        var diagnosticDisplayOptions = DisplayOptions.Canonical(limits.EffectiveMaxDisplayLength);
        var frontEndResult = await FrontEndPipeline.ProcessAsync(source, options).ConfigureAwait(false);

        if (frontEndResult.HasErrors)
        {
            return FrontEndFailureResult(frontEndResult, diagnosticDisplayOptions);
        }

        // The evaluation token is observed once the front end has succeeded (a front-end
        // failure wins over a cancelled evaluation token) and before the route decision walks
        // the program and the run cache is built. This is an async method, so the cancellation
        // reaches the caller through the returned task.
        evaluationCancellationToken.ThrowIfCancellationRequested();

        // Cache-pairing rule (async-capable cache exactly for asynchronous host-operation
        // configurations and for roots carrying deferred module regions):
        // Evaluator.CreateRunScopedZeroArgPropertyResultCache. The tree half of the rule is
        // decided ONCE for this run and shared by the cache pairing and the route rule. Its walk
        // observes the evaluation token in blocks of edges, so a large program is cancellable here.
        var program = new Expr.AlgorithmExpr(frontEndResult.ElaboratedRoot);
        var treeRequiresAsyncEvaluation = Evaluator.DecideTreeRequiresAsyncEvaluation(
            program, hostOperations, observations: null, evaluationCancellationToken);
        var observationSink = CreateObservationSink(frontEndResult, options);
        var zeroArgPropertyResultCache = Evaluator.CreateRunScopedZeroArgPropertyResultCache(
            program, hostOperations, observationSink, treeRequiresAsyncEvaluation);

        // One budget for the whole run, exactly as in Run; the host decimal-places settings
        // are likewise consumed only afterwards, by the shared projection.
        var evalResult = await Evaluator.RunCountedWithTopLevelPropertiesAsync(
            program,
            DecimalPlacesPropertyNames,
            zeroArgPropertyResultCache,
            options?.EvaluationLimits,
            hostOperations,
            options?.RandomSeed,
            treeRequiresAsyncEvaluation,
            evaluationCancellationToken).ConfigureAwait(false);

        return AttachPropertyObservations(
            ProjectEvaluationOutcome(
                frontEndResult,
                evalResult,
                limits,
                options?.MinDecimalPlaces,
                options?.MaxDecimalPlaces,
                diagnosticDisplayOptions,
                options?.TraversalObservations,
                evaluationCancellationToken),
            observationSink);
    }

    /// <summary>
    /// Shared front-end failure projection for <see cref="Run"/> and
    /// <see cref="RunAsync"/>. Every front-end error blocks evaluation, including
    /// errors in downloaded source: evaluating a recovery tree for more diagnostics
    /// would also execute host operations and consume evaluator resources.
    /// </summary>
    private static RunResult.ParseFailure FrontEndFailureResult(
        FrontEndResult frontEndResult,
        DisplayOptions diagnosticDisplayOptions)
    {
        var parseErrors = frontEndResult.Diagnostics
            .Where(d => d.Severity == DiagnosticSeverity.Error)
            .Select(KatLangError.FromDiagnostic)
            .ToArray();

        // Published results are read-only views, so a consumer cannot change one through a cast.
        return new RunResult.ParseFailure(SafeReadOnlyCollection.Over(parseErrors))
        {
            DisplayOptions = diagnosticDisplayOptions,
        };
    }

    /// <summary>
    /// The run's root-property observation sink (<see cref="RunOptions.ObservePropertyValues"/>),
    /// built from the FINAL elaborated root before evaluation can publish anything — or <c>null</c>,
    /// allocating nothing, when observation was not requested. Shared by <see cref="Run"/> and
    /// <see cref="RunAsync"/>; each run gets its own.
    /// </summary>
    private static RootPropertyObservationSink? CreateObservationSink(FrontEndResult frontEndResult, RunOptions? options)
        => options?.ObservePropertyValues == true
            ? new RootPropertyObservationSink(frontEndResult.ElaboratedRoot)
            : null;

    /// <summary>
    /// The ONE observation finalizer of <see cref="Run"/> and <see cref="RunAsync"/>: after the
    /// unchanged outcome projection and its cancellation checks, attaches the immutable snapshot of
    /// the run's root-property publications. Pure post-processing — the sink classifies each value
    /// with the context-free call-reference predicate and releases its records; nothing is
    /// evaluated, charged, or observed for cancellation, so the outcome itself cannot change.
    /// </summary>
    private static RunResult AttachPropertyObservations(RunResult outcome, RootPropertyObservationSink? observationSink)
        => observationSink is null
            ? outcome
            : outcome with { PropertyObservations = observationSink.Complete() };

    /// <summary>
    /// The context frame around a refused host-atom projection
    /// (<see cref="RunResult.Success.TryGetHostAtoms"/>), so the refusal does not read as if a
    /// collection the program built had exceeded the limit.
    /// </summary>
    internal const string HostAtomProjectionContext =
        "while projecting the result to host atoms (RunResult.Success.TryGetHostAtoms)";

    /// <summary>
    /// The ONE refusal of a host-atom projection that would exceed <paramref name="limit"/>
    /// entries, returned by <see cref="RunResult.Success.TryGetHostAtoms"/> and thrown, inside a
    /// <see cref="KatLangException"/>, by <see cref="EvaluateToAtoms"/> and
    /// <see cref="EvaluateToAtomsAsync"/>. The refused collection is the projection a host
    /// requested, not one the program built — every collection the program built fit the limit —
    /// so the message says so. The context frame changes neither the code
    /// (<see cref="KatLangErrorCode.CollectionSizeLimitExceeded"/>: <see cref="KatLangError.Code"/>
    /// resolves through frames) nor the span (none); the payload names the first entry that did
    /// not fit. <c>Evaluator.RunFlat*</c> keeps its bare error, which hosts may type-match.
    /// </summary>
    internal static KatLangError HostAtomProjectionRefusal(int limit)
        => KatLangError.FromEvalError(new EvalError.WithContext(
            HostAtomProjectionContext,
            new EvalError.CollectionSizeLimitExceeded(limit, limit + 1L)));

    /// <summary>
    /// Shared post-evaluation projection for <see cref="Run"/> and
    /// <see cref="RunAsync"/>: error classification, display-configuration resolution
    /// (<see cref="ResolveDisplayOptions"/>), the last evaluation-cancellation check, and success
    /// construction. Every failure it projects is rendered under the run's evaluation token
    /// (<see cref="KatLangError.FromRunEvalError"/>): a failure's near-miss suggestions are
    /// bounded per message and observe that token.
    /// <para>A success is NEVER flattened here (Q-40): how many numbers the value holds across
    /// its lists and sequences is no property of the evaluation, so it cannot fail one. The
    /// success carries the run's effective collection limit, and a host that wants the flat
    /// numeric list requests it (<see cref="RunResult.Success.TryGetHostAtoms"/>), which is the
    /// only place that bound can refuse.</para>
    /// <para>This is the run's COMPLETION BOUNDARY (RUN-03, Q-41): once the evaluator has
    /// returned, a cancellation of the evaluation token observed by these checks throws, carrying
    /// that token, instead of returning the computed <see cref="RunResult.Success"/>,
    /// <see cref="RunResult.EvalFailure"/> or <see cref="RunResult.NoProgramOutput"/>. The
    /// operation observer's test hook
    /// (<see cref="FrontEndTraversalObservations.BeforeRunCompletionChecks"/>) runs first and
    /// does nothing in production.</para>
    /// </summary>
    private static RunResult ProjectEvaluationOutcome(
        FrontEndResult frontEndResult,
        EvalResult<Evaluator.CountedRootProgramResult> evalResult,
        EvaluationLimits limits,
        int? hostMinDecimalPlaces,
        int? hostMaxDecimalPlaces,
        DisplayOptions diagnosticDisplayOptions,
        FrontEndTraversalObservations? observations,
        CancellationToken evaluationCancellationToken)
    {
        observations?.BeforeRunCompletionChecks?.Invoke(evalResult.IsError ? evalResult.Error : null);

        if (evalResult.IsError)
        {
            var evalError = KatLangError.FromRunEvalError(evalResult.Error, evaluationCancellationToken);
            if (IsTopLevelNoProgramOutput(evalResult.Error))
                return new RunResult.NoProgramOutput(frontEndResult.ElaboratedRoot, evalError)
                {
                    DisplayOptions = diagnosticDisplayOptions,
                };

            var evalErrors = SafeReadOnlyCollection.Over(new[] { evalError });
            return new RunResult.EvalFailure(frontEndResult.ElaboratedRoot, evalErrors)
            {
                DisplayOptions = diagnosticDisplayOptions,
            };
        }

        // The run's effective display configuration and rendering limit travel with the
        // result, so ToDisplayString and every formatter stay bounded and agree without
        // RunResult having to reach back for the RunOptions.
        var displayOptionsResult = ResolveDisplayOptions(
            frontEndResult.ElaboratedRoot,
            evalResult.Value.TopLevelProperties,
            hostMinDecimalPlaces,
            hostMaxDecimalPlaces,
            limits.EffectiveMaxDisplayLength);
        if (displayOptionsResult.IsError)
        {
            return new RunResult.EvalFailure(
                frontEndResult.ElaboratedRoot,
                SafeReadOnlyCollection.Over([KatLangError.FromRunEvalError(displayOptionsResult.Error, evaluationCancellationToken)]))
            {
                DisplayOptions = diagnosticDisplayOptions,
            };
        }

        // The run's last observation of its evaluation token: a cancellation that arrives after
        // the final evaluation checkpoint still throws instead of returning a success. Nothing is
        // walked here: the value is handed over as evaluation completed it, and the flat numeric
        // projection is built only when a host requests it, under the limit recorded below.
        evaluationCancellationToken.ThrowIfCancellationRequested();

        var output = evalResult.Value.Output;
        return new RunResult.Success(
            frontEndResult.ElaboratedRoot,
            output.Value,
            output.EmittedCount,
            ProjectOutputRowCounts(
                evalResult.Value.RootRowSlotCounts, frontEndResult.ElaboratedRoot.Output.Count, output),
            limits.EffectiveMaxCollectionItems)
        {
            DisplayOptions = displayOptionsResult.Value,
        };
    }

    /// <summary>
    /// Turns the root body's recorded per-row SLOT counts (<see cref="Evaluation.RootOutputRowRecorder"/>) into
    /// the per-row counts of <see cref="RunResult.Success.OutputRows"/>
    /// (<see cref="RunResult.Success.OutputRowCounts"/>), for the exported <paramref name="output"/>.
    /// Three quantities are kept apart: the physical slots each row stored, the emitted count the
    /// run propagated, and the rows the result presents. The row loop combines its slots with
    /// <c>CombineOutputSlots</c> (a sole slot is the value itself, otherwise the value is the
    /// sequence of the slots) and <see cref="RunResult.RowCountOf"/> applies the output-row rule to
    /// the emitted count, so:
    /// <list type="bullet">
    ///   <item>when the presented rows are as many as the stored slots, every slot is one entry and
    ///   keeps its recorded owner — no rows for no slots, the one value for the one slot, and the
    ///   items of the combined sequence for two or more;</item>
    ///   <item>when ONE slot was stored and it is presented as a different number of entries — the
    ///   many rule opens that value's own items — every entry belongs to the row that supplied
    ///   the slot, and the rows around it stay zero.</item>
    /// </list>
    /// Nothing else can come out of the row loop: every stored slot comes from a row that added at
    /// least one to the emitted count, and a spread that emitted exactly one stores exactly one, so
    /// two or more slots always present as that many items, and an output of no slots is never
    /// presented as one row.
    /// The remaining combinations are therefore an internal error, reported loudly instead of
    /// published as a partition that does not describe the rows; the sum is then guaranteed by the
    /// <see cref="RunResult.Success"/> constructor in every case. Counts only: no value is
    /// flattened or enumerated and nothing is evaluated, charged, or observed for cancellation.
    /// The array is the run's own and is completed in place.
    /// </summary>
    internal static int[] ProjectOutputRowCounts(int[]? rootRowSlotCounts, int rootRowCount, Evaluator.CountedResult output)
    {
        if (rootRowSlotCounts is null || rootRowSlotCounts.Length != rootRowCount)
        {
            throw new InvalidOperationException(
                "A successful run did not record its root output rows: the root program body must be "
                + "evaluated once by the shared output-row loop, over the elaborated root's own rows.");
        }

        var outputRowCount = RunResult.RowCountOf(output.Value, output.EmittedCount);
        long slotCount = 0;
        var lastSupplyingRow = -1;
        for (var row = 0; row < rootRowSlotCounts.Length; row++)
        {
            if (rootRowSlotCounts[row] == 0)
                continue;
            slotCount += rootRowSlotCounts[row];
            lastSupplyingRow = row;
        }

        if (slotCount == outputRowCount)
            return rootRowSlotCounts;

        if (slotCount == 1)
        {
            // The sole slot is the value itself, presented through its own items.
            rootRowSlotCounts[lastSupplyingRow] = outputRowCount;
            return rootRowSlotCounts;
        }

        throw new InvalidOperationException(
            $"The root output rows stored {slotCount} slots but the result presents {outputRowCount} output rows "
            + $"for an emitted count of {output.EmittedCount}.");
    }

    /// <summary>
    /// Parse and evaluate ONCE, returning the flat list of numeric atoms on success: one
    /// <see cref="Run(string, RunOptions?)"/> followed by one
    /// <see cref="RunResult.Success.TryGetHostAtoms"/> request on its result, made with the
    /// configured <see cref="RunOptions.EvaluationCancellationToken"/>.
    /// This is a lossy projection for numeric hosts: strings, Booleans, and structure
    /// boundaries are omitted, so it is not a display or serialization of the result. Use
    /// <see cref="Run(string, RunOptions?)"/> to retain the complete value and render it
    /// (<see cref="RunResult.ToDisplayString"/>, <see cref="RunResult.RenderDisplay"/>, or an
    /// <see cref="Formatting.OutputFormatter"/>).
    /// </summary>
    /// <exception cref="KatLangException">
    /// The program did not succeed — a parse or elaboration failure, an evaluation failure,
    /// or a program without output — and <see cref="KatLangException.Errors"/> carries the same
    /// structured errors the corresponding <see cref="RunResult"/> variant would. Or the program
    /// succeeded and its flat projection would hold more entries than the run's effective
    /// <see cref="EvaluationLimits.MaxCollectionItems"/>: <see cref="KatLangException.Errors"/>
    /// then carries the one refusal of <see cref="RunResult.Success.TryGetHostAtoms"/>
    /// (<see cref="KatLangErrorCode.CollectionSizeLimitExceeded"/>, no span, a message naming the
    /// projection). Such a program still has a structured result: obtain it with
    /// <see cref="Run(string, RunOptions?)"/>.
    /// </exception>
    /// <exception cref="OperationCanceledException">
    /// The configured source-processing token was cancelled during front-end processing,
    /// or the configured evaluation token was cancelled before or during evaluation, the
    /// projection of its outcome (see <see cref="Run(string, RunOptions?)"/>) or the walk that
    /// builds the flat list —
    /// cancellation propagates and is never wrapped in a <see cref="KatLangException"/>.
    /// </exception>
    /// <exception cref="ArgumentNullException"><paramref name="source"/> is null.</exception>
    /// <exception cref="ArgumentException">
    /// <see cref="RunOptions.AllowedHosts"/> contains a null, empty, or whitespace-only entry,
    /// <see cref="RunOptions.AllowAnyHost"/> is set together with <see cref="RunOptions.AllowedHosts"/>, or
    /// <see cref="RunOptions.MinDecimalPlaces"/> exceeds <see cref="RunOptions.MaxDecimalPlaces"/>.
    /// </exception>
    /// <exception cref="InvalidOperationException">
    /// The options require the asynchronous entry point (see <see cref="Run(string, RunOptions?)"/>).
    /// </exception>
    public static IReadOnlyList<Decimal128> EvaluateToAtoms(string source, RunOptions? options = null)
    {
        return Run(source, options) switch
        {
            RunResult.Success s => RequireHostAtoms(s, options),
            RunResult.NoProgramOutput n => throw new KatLangException([n.Diagnostic]),
            RunResult.ParseFailure p => throw new KatLangException(p.Errors),
            RunResult.EvalFailure e => throw new KatLangException(e.Errors),
        };
    }

    /// <summary>
    /// The flat projection of a completed run for <see cref="EvaluateToAtoms"/> and
    /// <see cref="EvaluateToAtomsAsync"/>: ONE <see cref="RunResult.Success.TryGetHostAtoms"/>
    /// request on the result the run returned — nothing is evaluated again — made with the run's
    /// evaluation token, so the host's one stop signal covers the walk as it covered the run. A
    /// refusal is thrown as the conveniences' <see cref="KatLangException"/>; cancellation
    /// propagates unchanged.
    /// </summary>
    private static IReadOnlyList<Decimal128> RequireHostAtoms(RunResult.Success success, RunOptions? options)
    {
        options?.TraversalObservations?.BeforeHostAtomRequest?.Invoke();
        return success.TryGetHostAtoms(out var atoms, out var refusal, options?.EvaluationCancellationToken ?? default)
            ? atoms
            : throw new KatLangException([refusal]);
    }

    /// <summary>
    /// Asynchronous counterpart of <see cref="EvaluateToAtoms"/>: one <see cref="RunAsync"/>
    /// followed by the same single projection request, with identical success and failure
    /// semantics. The walk that builds the flat list is synchronous CPU work over the completed
    /// value.
    /// Like <see cref="RunAsync"/>, it completes synchronously unless an incomplete
    /// <see cref="RunOptions.DownloadCode"/> download or asynchronous
    /// <see cref="RunOptions.HostOperations"/> awaitable genuinely suspends the run, or the
    /// async twin path continues a deep recursion on a fresh stack.
    /// </summary>
    /// <exception cref="KatLangException">
    /// The program failed, produced no output, or its numeric projection exceeded the effective
    /// collection limit. See <see cref="EvaluateToAtoms"/> for the structured errors.
    /// </exception>
    /// <exception cref="OperationCanceledException">
    /// <see cref="RunAsync"/> observed source-processing or evaluation cancellation, or
    /// the flat projection observed the configured evaluation token.
    /// </exception>
    /// <exception cref="ArgumentNullException"><paramref name="source"/> is null.</exception>
    /// <exception cref="ArgumentException">The options are invalid under <see cref="RunAsync"/>'s
    /// host admission or decimal-place rules.</exception>
    /// <remarks>Like <see cref="RunAsync"/>, every exception — including argument validation —
    /// is delivered through the returned task.</remarks>
    public static async Task<IReadOnlyList<Decimal128>> EvaluateToAtomsAsync(string source, RunOptions? options = null)
    {
        // MIRROR OF EvaluateToAtoms — keep in lock-step.
        return await RunAsync(source, options).ConfigureAwait(false) switch
        {
            RunResult.Success s => RequireHostAtoms(s, options),
            RunResult.NoProgramOutput n => throw new KatLangException([n.Diagnostic]),
            RunResult.ParseFailure p => throw new KatLangException(p.Errors),
            RunResult.EvalFailure e => throw new KatLangException(e.Errors),
        };
    }

    private static SourceSpan? FindTopLevelPropertyDeclarationSpan(Algorithm root, string name)
    {
        foreach (var property in root.Properties)
        {
            if (property.Name == name)
                return property.FirstDeclarationSpan;
        }

        return null;
    }

    /// <summary>
    /// The ONE place a completed run's display configuration is decided, shared by
    /// <see cref="Run"/> and <see cref="RunAsync"/>; the <see cref="RunResult"/> carries the
    /// outcome, so every rendering surface of that result reads the same values. A run has two
    /// independent presentation SETTINGS — the minimum and the maximum of displayed decimal places
    /// — and each can come from two origins:
    /// <list type="bullet">
    ///   <item>the SOURCE setting — the program root's own declared <c>MinDecimalPlaces</c> /
    ///   <c>MaxDecimalPlaces</c> property: <paramref name="sourceSettings"/> holds their evaluated
    ///   values in read order (minimum, maximum), validated here (one numeric value, integral,
    ///   <c>0</c> through <see cref="RunOptions.DecimalPlacesLimit"/>); an invalid value is its own
    ///   diagnostic whatever the host configured, because a host setting never replaces or excuses
    ///   a source one (a declared property whose EVALUATION failed never reaches this point: the
    ///   run has already failed with that error);</item>
    ///   <item>the HOST setting — <paramref name="hostMinDecimalPlaces"/> and
    ///   <paramref name="hostMaxDecimalPlaces"/> (<see cref="RunOptions.MinDecimalPlaces"/> and
    ///   <see cref="RunOptions.MaxDecimalPlaces"/>, each range-checked when the options were
    ///   initialized and checked as a pair at the engine entry point).</item>
    /// </list>
    /// The order is fixed: validate the source minimum, validate the source maximum, check the
    /// source pair, compose each setting with the host setting of the same name
    /// (<see cref="CombineDecimalPlaces"/>: an absent setting imposes nothing, both present give
    /// their minimum), check the effective pair. A minimum above a maximum — the program's own
    /// pair, or the effective pair across origins — is an error
    /// (<see cref="DecimalPlacesConflict"/>), never repaired by clamping, swapping, or dropping a
    /// value; neither setting ever supplies a value for the other.
    /// <para>Absence is structural, never a value: the evaluator's top-level property probe
    /// returns <c>null</c> exactly when the root declares no such property, so a declared
    /// <c>0</c>, a declared invalid value, and no declaration stay three distinct states for each
    /// property, and a <c>null</c> host setting means no host setting — never zero places. The
    /// host settings are pure configuration consumed after evaluation — they are never evaluated,
    /// so nothing about the run but its display depends on them.</para>
    /// </summary>
    private static EvalResult<DisplayOptions> ResolveDisplayOptions(
        Algorithm root,
        IReadOnlyList<Evaluator.CountedResult?> sourceSettings,
        int? hostMinDecimalPlaces,
        int? hostMaxDecimalPlaces,
        int maxDisplayLength)
    {
        if (ValidateSourceDecimalPlaces(root, MinDecimalPlacesPropertyName, sourceSettings[0], out var sourceMin) is { } invalidMin)
            return invalidMin;

        if (ValidateSourceDecimalPlaces(root, MaxDecimalPlacesPropertyName, sourceSettings[1], out var sourceMax) is { } invalidMax)
            return invalidMax;

        // The program's own pair first, whatever the host settings are: a host setting never
        // excuses an invalid source configuration.
        if (DecimalPlacesConflict(root, new DisplayOptions(sourceMin, sourceMax, null, null, maxDisplayLength)) is { } sourceConflict)
            return sourceConflict;

        var displayOptions = new DisplayOptions(
            sourceMin, sourceMax, hostMinDecimalPlaces, hostMaxDecimalPlaces, maxDisplayLength);
        return DecimalPlacesConflict(root, displayOptions) is { } effectiveConflict
            ? effectiveConflict
            : EvalResult<DisplayOptions>.Ok(displayOptions);
    }

    /// <summary>
    /// Validates one evaluated source decimal-places property: one numeric value, integral,
    /// non-negative, at most <see cref="RunOptions.DecimalPlacesLimit"/> — rejected, never
    /// clamped, with <see cref="EvalError.IllegalInEval"/> at the property's declaration.
    /// <paramref name="value"/> is <c>null</c> exactly when the root declares no such property
    /// (<paramref name="setting"/> is <c>null</c>).
    /// </summary>
    private static EvalError? ValidateSourceDecimalPlaces(
        Algorithm root,
        string name,
        Evaluator.CountedResult? setting,
        out int? value)
    {
        value = null;
        if (setting is not { } counted)
            return null;

        var number = counted.Value.AsNum();
        if (counted.EmittedCount != 1 || number is null)
            return DecimalPlacesError(root, name, $"{name} must be a single numeric value.");

        if (number.Value < 0)
            return DecimalPlacesError(root, name, $"{name} must be a non-negative integer.");

        if (!Decimal128.IsInteger(number.Value))
            return DecimalPlacesError(root, name, $"{name} must be an integer.");

        if (number.Value > RunOptions.DecimalPlacesLimit)
            return DecimalPlacesError(root, name, $"{name} must be between 0 and {RunOptions.DecimalPlacesLimit}.");

        // Validated integral and within [0, DecimalPlacesLimit], so the narrowing is exact.
        value = (int)number.Value;
        return null;
    }

    /// <summary>
    /// The ONE composition law of a decimal-places setting's two origins (Q-10 D-F, extended to
    /// both settings on 2026-11-12), used for <c>MinDecimalPlaces</c> and for
    /// <c>MaxDecimalPlaces</c> alike: the effective value is the minimum of the present ones; an
    /// absent setting (<c>null</c>) imposes nothing, and with neither present the result is
    /// <c>null</c> — that setting stays absent. Neither origin overrides the other, and neither
    /// setting ever supplies a value for the other. Both inputs are already validated counts in
    /// <c>0</c> through <see cref="RunOptions.DecimalPlacesLimit"/>.
    /// </summary>
    internal static int? CombineDecimalPlaces(int? sourceSetting, int? hostSetting)
        => (sourceSetting, hostSetting) switch
        {
            ({ } source, { } host) => Math.Min(source, host),
            ({ } source, null) => source,
            (null, { } host) => host,
            (null, null) => null,
        };

    /// <summary>
    /// The ONE consistency check of a pair of decimal-places settings: the pair
    /// <paramref name="displayOptions"/> composes — the program's own pair when it carries no host
    /// setting, the effective pair otherwise — is an error when its minimum exceeds its maximum,
    /// and <c>null</c> (no error) when either is absent or they are ordered. The failure is
    /// <see cref="EvalError.IllegalInEval"/>; its message names both values and where each came
    /// from (the program or the host; a value both origins supply equally is the program's), and it
    /// is positioned at the declaration of the source property supplying a conflicting value:
    /// <c>MinDecimalPlaces</c> when the minimum is the program's, otherwise
    /// <c>MaxDecimalPlaces</c>. Two complete, self-consistent pairs never conflict, so with a
    /// consistent host pair (the engine entry point's check) at least one conflicting value is
    /// always the program's.
    /// </summary>
    internal static EvalError? DecimalPlacesConflict(Algorithm root, DisplayOptions displayOptions)
    {
        if (displayOptions.MinDecimalPlaces is not { } min
            || displayOptions.MaxDecimalPlaces is not { } max
            || min <= max)
        {
            return null;
        }

        // The composition is a minimum, so an effective value is the program's exactly when the
        // program's own setting equals it — including the tie with an equal host setting.
        var minFromProgram = displayOptions.SourceMinDecimalPlaces == min;
        var maxFromProgram = displayOptions.SourceMaxDecimalPlaces == max;
        return DecimalPlacesError(
            root,
            minFromProgram ? MinDecimalPlacesPropertyName : MaxDecimalPlacesPropertyName,
            $"{MinDecimalPlacesPropertyName} must not exceed {MaxDecimalPlacesPropertyName}: " +
            $"the minimum is {min} (from the {DecimalPlacesOrigin(minFromProgram)}) " +
            $"and the maximum is {max} (from the {DecimalPlacesOrigin(maxFromProgram)}).");
    }

    private static string DecimalPlacesOrigin(bool fromProgram) => fromProgram ? "program" : "host";

    /// <summary>
    /// <see cref="RunResult.WithHostDecimalPlaces"/> for a <see cref="RunResult.Success"/>: the
    /// result the same run would have produced with the given (already validated) host settings.
    /// The source settings and the display-length bound travel unchanged and the effective pair is
    /// derived, so the outcome is decided by the same <see cref="DecimalPlacesConflict"/> a fresh
    /// run applies last. Nothing is evaluated.
    /// </summary>
    internal static RunResult ReapplyHostDecimalPlaces(
        RunResult.Success success,
        int? hostMinDecimalPlaces,
        int? hostMaxDecimalPlaces)
    {
        var displayOptions = success.DisplayOptions with
        {
            HostMinDecimalPlaces = hostMinDecimalPlaces,
            HostMaxDecimalPlaces = hostMaxDecimalPlaces,
        };

        if (DecimalPlacesConflict(success.Root, displayOptions) is { } conflict)
        {
            return new RunResult.EvalFailure(success.Root, SafeReadOnlyCollection.Over([KatLangError.FromEvalError(conflict)]))
            {
                DisplayOptions = DisplayOptions.Canonical(displayOptions.MaxDisplayLength),
                PropertyObservations = success.PropertyObservations,
            };
        }

        // A record copy shares every payload reference (root, value), keeps the emitted count and
        // the host-atom limit, and shares the ancillary output row counts. Nothing is projected.
        return success with { DisplayOptions = displayOptions };
    }

    /// <summary>
    /// The host's own pair, checked where a run begins — before parsing or evaluation — because
    /// two init-only properties cannot validate each other at initialization: each init accessor
    /// sees one property at a time, so a pair that is replaced one property after the other may
    /// pass through an inconsistent intermediate pair on the way to a valid final one. Each
    /// value's own range check stays in its init accessor.
    /// </summary>
    private static void RequireConsistentHostDecimalPlaces(RunOptions? options)
    {
        if (options is not null)
            RunOptions.ThrowIfHostDecimalPlacesConflict(options.MinDecimalPlaces, options.MaxDecimalPlaces, nameof(options));
    }

    private static EvalError DecimalPlacesError(Algorithm root, string propertyName, string message)
        => new EvalError.IllegalInEval(message) { Span = FindTopLevelPropertyDeclarationSpan(root, propertyName) };

    private static bool IsTopLevelNoProgramOutput(EvalError error)
        => error is EvalError.WithContext
        {
            ErrorContext: ProgramEvaluationContext,
            Inner: EvalError.MissingOutput,
        };

}
