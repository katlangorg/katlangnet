using System.Runtime.CompilerServices;
using KatLang.Evaluation;

namespace KatLang;

/// <summary>
/// DETACHED REUSE OF RETAINED RUNTIME-ALIAS CELLS (ledger R-1, November 2026; Lean-first:
/// <c>CellInputs</c>, <c>CellRecords</c>, <c>noteCellInput</c>, <c>servingDetached</c>,
/// <c>reuseRetainedCell</c> in <c>lean/KatLang.lean</c>, laws in
/// <c>KatLangArityLaws/RetainedCellReuse.lean</c>, retired 2026-12-13 with the rule).
/// <para>DELETED BY THE OWNER DECISION OF 2026-12-12 (option B with B1 (ii)): exposure is static and an exported
/// calculation inherits nothing from its reader, so the KEY decides reuse — no reader is judged
/// (<see cref="JudgeRetainedCellReuse"/> answers null), no recorded read is copied to a reader's record, and no
/// note refuses a read (no detached evaluation is served). The input records below stay as INERT bookkeeping, as
/// Lean's do, until a later task removes them. The rest of this summary describes the rule as it was.</para>
/// <para>THE RULE. A retained binding cell of a runtime-target alias (any non-parameter row:
/// <see cref="AliasBindingCell"/>) carries an INPUT RECORD (<see cref="AliasCellInputs"/>): the activation
/// watermark at its establishment and the activations below it that its computation has read inputs
/// through. The row's context is marked with the record (<see cref="EvalCtx.InputRecord"/>, carried on the
/// call-stack node like the watermark), so every input read of the cell's computation records itself on
/// it: a captured parameter read through its owner's activation (<see cref="CapturedParameterActivation"/>),
/// an admitted local-only property read through its key's activation
/// (<see cref="GetOrEvaluateZeroArgPropertyResultCore"/>) and an admitted access of a local-only member
/// through its owners' activations (<see cref="AliasCellInputs.AdmitMemberAccess"/>) — on a structural route, through an
/// <c>open</c> that provides the name, and, by the <c>open</c>-target rule, at every admitted local-only step of every target
/// of every level a consumed selection through the opens consulted (<see cref="AdmitOpenAccess"/>). A local-only alias's row is supplied
/// at the watermark of its declaring level (<see cref="EvalCtx.Reattach"/>), whichever reader reaches it
/// first, so the cell is never tied to the reader that happened to establish it.</para>
/// <para>THE REUSE. A READER's use of the cell's VALUE or CALLABLE (the bare read, the value view's
/// zero-supply invocation, the runtime step of the alias chase) is JUDGED BEFORE THE CHANNEL RUNS
/// (<see cref="RetainedCellAdmission"/>): a reader that DETACHES an input the cell is known to have read is
/// refused with the alias's own <see cref="EvalError.LocalOnlyProperty"/> and nothing of the cell runs — no
/// demand, no effect. Every other reader is ADMITTED and the channel runs serving its detached owners
/// (<see cref="EvaluationBudget.EnterServing"/>).</para>
/// <para>THE DEMAND DECIDES (owner decision, November 24 2026). The computation can go on after the channel
/// answered: a lazy collection position or a captured call's argument created in it runs later, in the
/// context it was created in, and records its reads then. Such a read is REFUSED, with its own refusal,
/// exactly while a detached evaluation that detaches the activation is being served — an exported
/// evaluation in progress, or a reader whose reuse is running the cell's channel — and the read is an
/// input of a cell that admitted a reader detaching it. A read an ATTACHED reader demands is never
/// refused: after a detached reader counted a lazy list, the list's own row reads every position with its
/// own inputs. On the recorded routes an exported evaluation never takes an enclosing call's input from a retained
/// cell, whichever row came first and whichever channel is cold, while a cell whose computation read no
/// such input — an independent row, or one the exported evaluation owns itself — is shared exactly as
/// before.</para>
/// </summary>
public static partial class Evaluator
{
    /// <summary>
    /// THE INPUT RECORD of one retained runtime-alias binding cell (ledger R-1; Lean <c>CellInputs</c>):
    /// <see cref="Watermark"/> is the run's activation watermark when the cell was established, so an
    /// activation whose serial is below it existed then and a read through a later one is the cell's own
    /// work — the serials its computation has read an input through (each once; their least is cached:
    /// <c>InputDependencies.Least</c>), the owners detached by readers ADMITTED to reuse the cell, and the
    /// records of the cells whose computation reused this one (its reads are theirs too, while they are
    /// inputs of those cells as well). A reuse is
    /// refused exactly to a reader that detaches one of the reads (Lean <c>RetainedCellReuse.trace_dependsFor</c>):
    /// a reader detaches only its enclosing calls, so the read of a returned callable's level is shared.
    /// Every operation runs under the run's ONE retained-cell gate
    /// (<see cref="EvaluationBudget.RetainedCellGate"/>): a note checks and writes every record it reaches
    /// as one step, as Lean's does.
    /// <para>Each live reader keeps the dependency information for its inputs. A producer points to its
    /// readers weakly and keeps the applicable detached activation serials along any forwarding path.
    /// Those serials survive collection of a reader. A live path can outlive an intermediate call
    /// without keeping that call's cell, activation, or cached values alive.</para>
    /// </summary>
    internal sealed class AliasCellInputs(long watermark, EvaluationBudget budget)
    {
        private readonly EvaluationBudget _budget = budget;
        private readonly InputDependencies _inputs = new(watermark);

        internal long Watermark => _inputs.Watermark;

        /// <summary>The retained cell this record belongs to (set once the cell exists).</summary>
        internal NeedCell? Cell { get; set; }

        /// <summary>
        /// Whether any recorded activation lies below <paramref name="detachedBefore"/>
        /// (Lean <c>CellInputs.dependsBelow</c>). Reader admission also checks the detached owners.
        /// </summary>
        internal bool DependsBelow(long detachedBefore) => _inputs.DependsBelow(detachedBefore);

        /// <summary>
        /// WHAT A DETACHED REUSE REPORTS (Lean <c>aliasReuseRefusal</c>): the
        /// <see cref="EvalError.LocalOnlyProperty"/> of the alias's own property, with its actual name, its
        /// stored exposure (exported or local-only) and its required names, and the refusal's own reason
        /// <see cref="LocalOnlyPropertyReason.NamedAliasReuse"/> (owner decision of 2026-12-07); or, for an
        /// alias that is no property of its declaring scope (an inline alias block), Lean's placeholders: the
        /// name <see cref="UnnamedAliasName"/> and <see cref="PropertyExposure.LocalOnlyConditionalAlgorithm"/>,
        /// with the reason <see cref="LocalOnlyPropertyReason.UnnamedAliasReuse"/> (owner decision of
        /// 2026-12-04). Both reasons are set here and nowhere else: a direct access to a local-only member,
        /// or a host-built conditional member with the same description and name, keeps
        /// <see cref="LocalOnlyPropertyReason.Exposure"/>.
        /// Built when it is reported, from the alias the cell's row was entered under (the head
        /// of the row's context), so the record keeps no reference of its own to it.
        /// <paramref name="detachedOwner"/> is the detached activation the judgment found
        /// (<see cref="Admit"/>; <see cref="EvalError.LocalOnlyProperty.DetachedOwnerSerial"/>, diagnostic only), so the
        /// exported property whose evaluation detached it names itself (<see cref="FrameDetachedInputRefusal"/>);
        /// 0 for a refusal that is only described, never reported.
        /// </summary>
        internal EvalError Refusal(long detachedOwner = 0)
            => Cell?.Suspension?.Caller.Head is Algorithm.Alias alias && AliasOwnProperty(alias, _budget) is { } property
                ? LocalOnlyPropertyError(DetachedReuseDescription, property, LocalOnlyPropertyReason.NamedAliasReuse, detachedOwner)
                : new EvalError.LocalOnlyProperty(DetachedReuseDescription, UnnamedAliasName, PropertyExposure.LocalOnlyConditionalAlgorithm)
                {
                    Reason = LocalOnlyPropertyReason.UnnamedAliasReuse,
                    DetachedOwnerSerial = detachedOwner,
                };

        /// <summary>
        /// Records an input read through the activation <paramref name="serial"/>; true when it is REFUSED
        /// instead (Lean <c>noteCellInput</c> over <c>CellRecords.lateRefused</c>): a detached evaluation that
        /// detaches the activation is being served, and the read is an input of a cell that admitted a
        /// reader detaching it. The caller then reports the read's own refusal. A read through an activation
        /// the cell's own computation recorded is no input: it is neither recorded nor refused. Never true since
        /// the owner decision of 2026-12-12 (option B): no detached evaluation is served.
        /// </summary>
        internal bool Note(long serial)
        {
            lock (_budget.RetainedCellGate)
                return _inputs.Note(serial, _budget.ServingDetached);
        }

        // Accessibility has already checked every requirement. Commit the reads as one operation,
        // so a later owner's refusal cannot leave a prefix on the retained cell. A refused access reports the
        // owner that refused it (`refused`, else 0): the first one, in requirement order, that a served
        // detached evaluation detaches.
        internal bool AdmitMemberAccess(List<long>? owners, out long refused)
        {
            lock (_budget.RetainedCellGate)
                return _inputs.TakeReads(owners, _budget.ServingDetached, out refused);
        }

        /// <summary>
        /// THE JUDGMENT of a reuse by a reader whose watermark is <paramref name="detachedBefore"/>, whose detached
        /// owners are <paramref name="owners"/> and whose own record (inside a retained cell's computation) is
        /// <paramref name="reader"/>, BEFORE the channel runs (Lean <c>CellRecords.admit</c>): the cell's refusal
        /// when the reader DETACHES an input the cell is known to have read — one of its recorded reads is an
        /// enclosing call of the reader below the reader's watermark (Lean <c>CellInputs.dependsFor</c>, exact:
        /// RETURNED CALLABLES ACROSS DETACHED READS); the same refusal when one of its recorded reads, taken into
        /// the reader's record, lands among the owners detached by a reader admitted there while that is served (then none is taken);
        /// else every recorded read becomes the reader's record's read and the reader is ADMITTED — its
        /// detached owners join the recorded reader owners, and subsequent reads propagate to the reader. One step
        /// under the gate. A refusal records the detached activation it found (<see cref="Refusal"/>): the
        /// recorded read the reader detaches, or the one refused in the reader's record — the innermost such
        /// call when there are several, so the report does not depend on the order the reads were recorded in.
        /// </summary>
        internal EvalError? Admit(long detachedBefore, DetachedOwnerSet? owners, AliasCellInputs? reader)
        {
            lock (_budget.RetainedCellGate)
            {
                if (_inputs.DependsFor(detachedBefore, owners, out var detached))
                    return Refusal(detached);
                if (reader is not null && !_inputs.ForwardReadsTo(reader._inputs, _budget.ServingDetached, out detached))
                    return Refusal(detached);
                _inputs.Admit(DetachedOwnerSet.Union(null, owners, detachedBefore), reader?._inputs);
                return null;
            }
        }

        // Only scalar access facts and edges belong here. In particular this object has no pointer to
        // its owning AliasCellInputs, which would also keep the intermediate NeedCell and call alive.
        private sealed class InputDependencies(long watermark)
        {
            private long _least = long.MaxValue;
            private DetachedOwnerSet? _admittedOwners;
            internal long Watermark { get; } = watermark;
            private HashSet<InputDependencies>? _sources;
            private ConditionalWeakTable<InputDependencies, object>? _readers;

            // Every serial below the watermark the computation has read an input through, each once
            // (membership in Lean `CellInputs.reads`); null while it has read none. Written and read under the gate.
            private HashSet<long>? _reads;

            // The least of the reads (long.MaxValue while there is none), cached so that the watermark observer
            // answers without the gate and DependsFor exits early. Lean keeps no such field: `CellInputs.dependsBelow`
            // asks the reads (ledger E-31), and a cached least read answers as the reads do exactly when it is their
            // least (`CellInputsErasure.dependsBelow_agree_iff_consistent`), which Record maintains.
            internal long Least => Volatile.Read(ref _least);
            internal bool DependsBelow(long detachedBefore) => Least < detachedBefore;

            // Lean `CellInputs.dependsFor`: a recorded read below the reader's watermark that is one of its
            // detached owners (its enclosing calls). No owner, or no read below the watermark: never (the judgment
            // implies the observer, Lean `RetainedCellReuse.dependsFor_dependsBelow`). `detached` is the read
            // the refusal reports, the greatest such serial (the reader's innermost such call), else 0: a set
            // has no order of its own to report by, and only a refusal pays for the whole scan.
            internal bool DependsFor(long detachedBefore, DetachedOwnerSet? owners, out long detached)
            {
                detached = 0;
                if (owners is null || Least >= detachedBefore)
                    return false;
                foreach (var serial in _reads!)
                {
                    if (serial < detachedBefore && serial > detached && owners.Contains(serial))
                        detached = serial;
                }
                return detached != 0;
            }

            // The catch-up of an admission (Lean: the `reads` fold of `CellRecords.admit`): every recorded read
            // becomes the reader's read, as far as it is an input there; false — and nothing recorded — when one
            // of them would be refused there while `serving` is served (`refused`: the greatest such read).
            internal bool ForwardReadsTo(InputDependencies reader, DetachedOwnerSet? serving, out long refused)
            {
                if (reader.TakeReads(_reads, serving, out refused))
                    return true;
                foreach (var serial in _reads!)
                {
                    if (serial > refused && reader.Refuses(serial, serving))
                        refused = serial;
                }
                return false;
            }

            // `refused` is the first read, in the order given, that is refused (else 0).
            internal bool TakeReads(IReadOnlyCollection<long>? reads, DetachedOwnerSet? serving, out long refused)
            {
                refused = 0;
                if (reads is null) return true;
                foreach (var serial in reads)
                {
                    if (Refuses(serial, serving))
                    {
                        refused = serial;
                        return false;
                    }
                }
                foreach (var serial in reads)
                    _ = Note(serial, serving: null);
                return true;
            }

            private bool Refuses(long serial, DetachedOwnerSet? serving) => serving?.Contains(serial) == true && _admittedOwners?.Contains(serial) == true;

            internal void Admit(DetachedOwnerSet? owners, InputDependencies? reader)
            {
                if (reader is not null && !ReferenceEquals(reader, this))
                {
                    // A live reader needs all its inputs. Producers point back weakly so the
                    // completion of a call can release both its cell and its dependency record.
                    if ((reader._sources ??= []).Add(this))
                        (_readers ??= new()).Add(reader, this);
                    owners = DetachedOwnerSet.Union(owners, reader._admittedOwners, Watermark);
                }

                // Propagate detached serials back to the sources while the reader is live. Each source
                // keeps only reads external at every cell on this path, even after the reader is collected.
                if (!AddOwners(owners) || _sources is null) return;
                var work = new Stack<InputDependencies>();
                work.Push(this);
                while (work.TryPop(out var node))
                {
                    foreach (var source in node._sources!)
                        if (source.AddOwners(node._admittedOwners) && source._sources is not null)
                            work.Push(source);
                }
            }

            private bool AddOwners(DetachedOwnerSet? owners)
            {
                var previous = _admittedOwners;
                _admittedOwners = DetachedOwnerSet.Union(previous, owners, Watermark);
                return !ReferenceEquals(previous, _admittedOwners);
            }

            internal bool Note(long serial, DetachedOwnerSet? serving)
            {
                if (Refuses(serial, serving))
                    return true;
                if (!Record(serial) || _readers is null)
                    return false;

                var work = new Stack<InputDependencies>();
                work.Push(this);
                while (work.TryPop(out var node))
                {
                    foreach (var (reader, _) in node._readers!)
                        if (reader.Record(serial) && reader._readers is not null)
                            work.Push(reader);
                }
                return false;
            }

            // Records a read below the watermark that is new to the record (Lean `CellInputs.note`): true then, so
            // the read is passed on to the readers; a read the record already has reached them when it was first
            // recorded, and an admission forwards every read the reader has not seen (ForwardReadsTo).
            private bool Record(long serial)
            {
                if (serial >= Watermark)
                    return false;
                var reads = _reads ??= [];
                if (!reads.Add(serial))
                    return false;
                if (serial < _least)
                    Volatile.Write(ref _least, serial);
                return true;
            }
        }
    }

    // Describes the source of the refused input (Lean `detachedReadDescription`). Even a root alias can record one.
    internal const string DetachedReuseDescription = "an enclosing call";

    // The name Lean's `aliasReuseRefusal` reports for an alias with no property of its own. Like that refusal's
    // conditional exposure it is a placeholder, not the name of a declaration.
    internal const string UnnamedAliasName = "alias";

    /// <summary>
    /// THE INPUT RECORD of the retained binding cell <paramref name="cell"/>, or null for every other cell
    /// (a parameter row's own cell, an argument's cell): the record its row's context was marked with,
    /// when it belongs to this very cell.
    /// </summary>
    private static AliasCellInputs? RetainedCellRecord(NeedCell cell)
        => cell.Suspension?.Caller.InputRecord is { } record && ReferenceEquals(record.Cell, cell) ? record : null;

    /// <summary>
    /// THE JUDGMENT OF A REUSE of the retained cell <paramref name="cell"/> by the reader <paramref name="ctx"/>,
    /// BEFORE its channel runs (ledger R-1; Lean <c>judgeRetainedCellReuse</c>): the cell's refusal for a
    /// reader that detaches an input the cell is known to have read, or null — then the reader is admitted,
    /// and for a reader inside a retained cell's computation the cell's recorded read becomes that cell's
    /// read too (<see cref="AliasCellInputs.Admit"/>). A reader outside every exported evaluation and every
    /// retained cell's computation is never judged (Lean's judgment changes nothing for it). A run that has
    /// already ended in a terminal failure reports that failure, as every later operation of it does: the
    /// failure that has occurred keeps its precedence. Since the owner decision of 2026-12-12 (option B) the
    /// judgment is deleted (<see cref="JudgeRetainedCellReuse"/> answers null): no reader is refused, and no
    /// recorded read is copied to a reader's record (Lean calls <c>judgeRetainedCellReuse</c> nowhere).
    /// </summary>
    internal static EvalError? RetainedCellAdmission(NeedCell cell, in EvalCtx ctx)
    {
        if (ctx.CallStack is not AnnotatedReadOnlyList<Algorithm>)
            return null;
        return JudgeRetainedCellReuse(cell, ctx);
    }

    // THE JUDGMENT IS DELETED (owner decision 2026-12-12, option B): the key decides reuse, so no reader is judged
    // and no recorded read is copied (Admit is not called). Inert until the input records themselves are removed.
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static EvalError? JudgeRetainedCellReuse(NeedCell cell, EvalCtx ctx)
        => null;

    /// <summary>
    /// A retained cell's VALUE read as a REUSE by the reader <paramref name="ctx"/>: a runtime alias's bare
    /// read and a value view's zero-supply invocation (ledger R-1; Lean <c>reuseRetainedCell</c> in
    /// <c>aliasValue</c> and the value view's demand). The reader is judged first; an admitted reader's
    /// demand runs serving its detached owners, so a read the cell's computation makes now through an activation
    /// the reader detaches is refused where it happens. Out of line, with its asynchronous twin, so that a
    /// caller's asynchronous state machine is the one it had before the judgment existed: the caller awaits
    /// one call whose arguments are evaluated before the await, and nothing is spilled across it.
    /// </summary>
    internal static EvalResult<CountedResult> RetainedCellValue(NeedCell cell, EvalCtx ctx)
        => ctx.CallStack is AnnotatedReadOnlyList<Algorithm> ? JudgedRetainedCellValue(cell, ctx) : cell.Demand();

    /// <summary>MIRROR OF <see cref="RetainedCellValue"/> — keep in lock-step.</summary>
    internal static ValueTask<EvalResult<CountedResult>> RetainedCellValueAsync(NeedCell cell, EvalCtx ctx)
        => ctx.CallStack is AnnotatedReadOnlyList<Algorithm> ? JudgedRetainedCellValueAsync(cell, ctx) : cell.DemandAsync();

    /// <summary>
    /// <see cref="RetainedCellValue"/> for an ANNOTATED reader (inside an exported evaluation or a retained
    /// cell's computation): the judgment, then the demand between the two halves of the serving bracket
    /// (<see cref="EvaluationBudget.EnterServing"/> / <see cref="EvaluationBudget.ExitServing"/>, which keep
    /// the previously served owners on the budget, so nothing is held across the demand).
    /// </summary>
    private static EvalResult<CountedResult> JudgedRetainedCellValue(NeedCell cell, EvalCtx ctx)
    {
        if (JudgeRetainedCellReuse(cell, ctx) is { } refusal)
            return refusal;
        ctx.Budget.EnterServing(ctx.ServingOwners);
        try { return cell.Demand(); }
        finally { ctx.Budget.ExitServing(); }
    }

    /// <summary>MIRROR OF <see cref="JudgedRetainedCellValue"/> — keep in lock-step.</summary>
    private static async ValueTask<EvalResult<CountedResult>> JudgedRetainedCellValueAsync(NeedCell cell, EvalCtx ctx)
    {
        if (JudgeRetainedCellReuse(cell, ctx) is { } refusal)
            return refusal;
        ctx.Budget.EnterServing(ctx.ServingOwners);
        try { return await cell.DemandAsync().ConfigureAwait(FoldTrampoline.CaptureFoldContext); }
        finally { ctx.Budget.ExitServing(); }
    }
}
