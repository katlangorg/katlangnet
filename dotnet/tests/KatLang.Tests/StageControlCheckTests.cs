using System.Reflection;
using KatLang.Evaluation;

namespace KatLang.Tests;

/// <summary>
/// THE STAGE CONTROL CHECK (owner decision 2026-12-08, option 1; ledger E-33). Building a <c>map</c> or <c>filter</c>
/// stage first checks the STRUCTURE of its prepared controls: as many controls as the metadata declares descriptors,
/// the first descriptor the callback slot (<c>Algorithm</c>), and its control a callback control (a supplied cell or a
/// resolved algorithm), with any further control matching its descriptor. A missing, extra or wrongly typed control
/// is the internal metadata diagnostic, returned BY THE
/// CONSTRUCTION — over a known-empty input too, for a stage that is never read, before any input position is found or
/// read and before the callback is projected, resolved or invoked. The former accessor checked the count and the
/// callback slot. C# called it at the first step. Lean called it at construction except for empty ordinary
/// collections and single supplied callback cells.
/// <para>Two hand-built seams reach the check, since the binder prepares well-formed controls for the builtins' own
/// metadata. HAND-BUILT METADATA goes through the binder (<c>ApplyBuiltinCountedSequence</c> and its asynchronous
/// twin), which prepares the controls that metadata declares: no callback slot, or a value or whole-number slot.
/// The binder can also prepare an algorithm control from a hand-built argument with neither a cell nor an algorithm.
/// HAND-BUILT CONTROLS go straight to the positional consumer (<c>EvalPositionalBuiltin</c>): a missing, an extra
/// or a value control, or a further declared slot with a mismatched control. Every malformed row runs on both routes
/// over ordinary and pending lists (a <c>filter</c> stage's result), including known-empty inputs.</para>
/// <para>A VALID control keeps every lazy behaviour (contrast rows here; the cell-less rows are
/// <see cref="HandBuiltCallbackStageTests"/>): the construction projects nothing, the first item stays readable when
/// the callback fails on the second, and an empty input never uses the callback. Lean runs corresponding rows in
/// <c>lean/KatLangArityLaws/StageControlCheckGuards.lean</c>.</para>
/// </summary>
public sealed class StageControlCheckTests
{
    private delegate EvalResult<Evaluator.CountedResult> ApplyResolved(
        BuiltinId builtin, IReadOnlyList<Evaluator.ResolvedArgumentAlgorithm> resolvedArgs, Evaluator.EvalCtx ctx,
        IReadOnlyList<(string Name, Result Value)> valEnv);

    private delegate ValueTask<EvalResult<Evaluator.CountedResult>> ApplyResolvedAsync(
        BuiltinId builtin, IReadOnlyList<Evaluator.ResolvedArgumentAlgorithm> resolvedArgs, Evaluator.EvalCtx ctx,
        IReadOnlyList<(string Name, Result Value)> valEnv);

    private delegate EvalResult<Evaluator.CountedResult> ApplySequence(
        BuiltinId builtin, SequenceBuiltinMetadata metadata, IReadOnlyList<Evaluator.ResolvedArgumentAlgorithm> args,
        Evaluator.EvalCtx ctx, IReadOnlyList<(string Name, Result Value)> valEnv);

    private delegate ValueTask<EvalResult<Evaluator.CountedResult>> ApplySequenceAsync(
        BuiltinId builtin, SequenceBuiltinMetadata metadata, IReadOnlyList<Evaluator.ResolvedArgumentAlgorithm> args,
        Evaluator.EvalCtx ctx, IReadOnlyList<(string Name, Result Value)> valEnv);

    private static readonly ApplyResolved ApplySynchronous = Method("ApplyBuiltinCountedResolved").CreateDelegate<ApplyResolved>();

    private static readonly ApplyResolvedAsync ApplyAsynchronous =
        Method("ApplyBuiltinCountedResolvedAsync").CreateDelegate<ApplyResolvedAsync>();

    private static readonly ApplySequence SequenceSynchronous = Method("ApplyBuiltinCountedSequence").CreateDelegate<ApplySequence>();

    private static readonly ApplySequenceAsync SequenceAsynchronous =
        Method("ApplyBuiltinCountedSequenceAsync").CreateDelegate<ApplySequenceAsync>();

    /// <summary>The positional consumer: its controls are a private type, so it is invoked through reflection.</summary>
    private static readonly MethodInfo PositionalConsumer = Method("EvalPositionalBuiltin");

    private static readonly MethodInfo PositionsOfMethod = Method("PositionsOf");

    private static readonly Type ControlType =
        typeof(Evaluator).GetNestedType("PreparedSequenceBuiltinSuffixArg", BindingFlags.NonPublic)!;

    private static MethodInfo Method(string name)
        => typeof(Evaluator).GetMethod(name, BindingFlags.NonPublic | BindingFlags.Static)
            ?? throw new InvalidOperationException($"Evaluator.{name} was not found.");

    // ── The runs ──────────────────────────────────────────────────────────────────────────────────

    /// <summary>One evaluation context per row, shared by every construction and read of the row.</summary>
    private sealed class Run(bool asynchronous)
    {
        public Evaluator.EvalCtx Ctx { get; } = Evaluator.EvalCtx.Empty;

        public bool Asynchronous => asynchronous;

        private static readonly IReadOnlyList<(string Name, Result Value)> NoValues = [];

        /// <summary>A call through the builtin's own metadata.</summary>
        public async Task<EvalResult<Evaluator.CountedResult>> Apply(BuiltinId builtin, params Evaluator.ResolvedArgumentAlgorithm[] args)
            => asynchronous ? await ApplyAsynchronous(builtin, args, Ctx, NoValues) : ApplySynchronous(builtin, args, Ctx, NoValues);

        /// <summary>A call through HAND-BUILT METADATA: the binder prepares the controls it declares.</summary>
        public async Task<EvalResult<Evaluator.CountedResult>> ApplyWith(
            BuiltinId builtin, SequenceBuiltinMetadata metadata, params Evaluator.ResolvedArgumentAlgorithm[] args)
            => asynchronous
                ? await SequenceAsynchronous(builtin, metadata, args, Ctx, NoValues)
                : SequenceSynchronous(builtin, metadata, args, Ctx, NoValues);

        /// <summary>The positional consumer over <paramref name="collection"/> with hand-built controls.</summary>
        public async Task<EvalResult<Evaluator.CountedResult>> BuildOver(
            BuiltinId builtin, Array controls, Result collection, SequenceBuiltinMetadata? metadata = null)
        {
            var positions = PositionsOfMethod.Invoke(null, [collection]);
            var built = (ValueTask<EvalResult<Evaluator.CountedResult>>)PositionalConsumer.Invoke(
                null, [builtin, metadata ?? OwnMetadata(builtin), controls, positions, Ctx, NoValues, asynchronous])!;
            return await built;
        }

        /// <summary>A stage built with the builtin's own metadata; it must succeed.</summary>
        public async Task<Result> Stage(BuiltinId builtin, Result collection, Evaluator.ResolvedArgumentAlgorithm callback)
        {
            var built = await Apply(builtin, Supplied(collection), callback);
            Assert.True(built.IsOk, built.IsError ? built.Error.ToString() : null);
            return built.Value.Value;
        }

        /// <summary>Reads <paramref name="list"/> with <paramref name="reader"/> (<c>first</c>, <c>last</c>, <c>count</c>).</summary>
        public Task<EvalResult<Evaluator.CountedResult>> Read(BuiltinId reader, Result list) => Apply(reader, Supplied(list));
    }

    // ── Callbacks, controls and metadata ──────────────────────────────────────────────────────────

    // 10 / (2 - x): 10 at 1, a division by zero at 2.
    private static Expr Quotient()
        => new Expr.Binary(BinaryOp.Div, new Expr.Num(10), new Expr.Binary(BinaryOp.Sub, new Expr.Num(2), new Expr.Param("x")));

    private static Algorithm Callback(Expr output) => new Algorithm.User(
        Parent: null,
        ParameterPatterns: [new CaptureParameterPattern("x")],
        Opens: [],
        Properties: [],
        Output: [output]);

    /// <summary><c>F(x) = 10 / (2 - x)</c>: <c>10</c> at <c>1</c>, a division by zero at <c>2</c>.</summary>
    private static Algorithm Reciprocal() => Callback(Quotient());

    /// <summary><c>P(x) = 10 / (2 - x) > 0</c>: <c>true</c> at <c>1</c>, a division by zero at <c>2</c>.</summary>
    private static Algorithm PositiveReciprocal()
        => Callback(new Expr.Comparison(Quotient(), [new ComparisonLink(ComparisonOp.Gt, new Expr.Num(0))]));

    /// <summary><c>G(x) = 1 / 0</c>: fails whenever it is used.</summary>
    private static Algorithm AlwaysFails() => Callback(new Expr.Binary(BinaryOp.Div, new Expr.Num(1), new Expr.Num(0)));

    private static Algorithm KeepAll() => Callback(new Expr.BoolLiteral(true));

    private static Algorithm RejectAll() => Callback(new Expr.BoolLiteral(false));

    /// <summary>The callback that fails at the second item: <c>F</c> for <c>map</c>, <c>P</c> for <c>filter</c>.</summary>
    private static Algorithm FailsAtTheSecondItem(BuiltinId builtin) => builtin == BuiltinId.map ? Reciprocal() : PositiveReciprocal();

    private static Evaluator.ResolvedArgumentAlgorithm Supplied(Result value)
        => new(null) { Cell = NeedCell.Ready(new(value, value.ValueCount())) };

    private static Evaluator.ResolvedArgumentAlgorithm HandBuilt(Algorithm callback) => new(callback);

    /// <summary>
    /// A supplied callback cell that COUNTS: its VALUE is never demanded by a collection builtin (an invoking slot reads
    /// its CALLABLE), and its CALLABLE projection is counted — the projection every use of a supplied callback makes
    /// first.
    /// </summary>
    private sealed class CountingCallback
    {
        public int Projections;
        public int ValueDemands;
        public NeedCell Cell { get; }

        public CountingCallback(Algorithm callback, Evaluator.EvalCtx ctx)
        {
            Cell = new NeedCell(
                () =>
                {
                    ValueDemands++;
                    throw new InvalidOperationException("A callback's VALUE is never demanded.");
                },
                () =>
                {
                    ValueDemands++;
                    throw new InvalidOperationException("A callback's VALUE is never demanded.");
                },
                () =>
                {
                    Projections++;
                    return EvalResult<Algorithm?>.Ok(callback);
                },
                budget: ctx.Budget);
        }

        public Evaluator.ResolvedArgumentAlgorithm Argument => new(null) { Cell = Cell };
    }

    private static SequenceBuiltinMetadata OwnMetadata(BuiltinId builtin)
        => BuiltinRegistry.GetBuiltin(builtin).SequenceMetadata!.Value;

    /// <summary>The name of the builtin's one declared callback slot.</summary>
    private static string Slot(BuiltinId builtin) => OwnMetadata(builtin).SuffixArgs[0].Name;

    private static SequenceBuiltinMetadata Declaring(params SequenceBuiltinSuffixArgDescriptor[] descriptors)
        => new(descriptors, SequenceBuiltinEmptyPolicy.AllowEmpty, SequenceBuiltinItemShapeConstraint.Any);

    private static object CallbackControl(NeedCell? cell)
    {
        var control = Activator.CreateInstance(ControlType.GetNestedType("AlgorithmArg")!, [null])!;
        control.GetType().GetProperty("Cell", BindingFlags.NonPublic | BindingFlags.Instance)!.SetValue(control, cell);
        return control;
    }

    private static object ValueControl(Result value) => Activator.CreateInstance(ControlType.GetNestedType("ValueArg")!, [value])!;

    private static Array Controls(params object[] controls)
    {
        var array = Array.CreateInstance(ControlType, controls.Length);
        for (var index = 0; index < controls.Length; index++)
            array.SetValue(controls[index], index);
        return array;
    }

    // ── The malformed shapes and their pinned diagnostic ─────────────────────────────────────────

    /// <summary>The malformed shapes: hand-built metadata through the binder, hand-built controls straight to the consumer.</summary>
    public enum Shape
    {
        /// <summary>Metadata that declares no control: no callback slot, so no control is prepared.</summary>
        NoCallbackSlot,

        /// <summary>Metadata whose one control is a VALUE slot: the binder prepares a value control.</summary>
        ValueSlot,

        /// <summary>Metadata whose one control is a WHOLE-NUMBER slot: the binder prepares a whole-number control.</summary>
        WholeNumberSlot,

        /// <summary>The builtin's own metadata with NO control.</summary>
        MissingControl,

        /// <summary>The builtin's own metadata with TWO callback controls.</summary>
        ExtraControl,

        /// <summary>The builtin's own metadata with a VALUE control in the callback slot.</summary>
        ValueControl,

        /// <summary>A callback argument with neither a supplied cell nor a resolved algorithm.</summary>
        MissingCallbackPayload,

        /// <summary>A valid callback followed by a VALUE control for a declared whole-number slot.</summary>
        WrongFurtherControl,

        /// <summary>A valid callback followed by an eager VALUE control for a declared deferred slot.</summary>
        EagerFurtherControl,

        /// <summary>A valid callback followed by an algorithm control with neither payload.</summary>
        MissingFurtherCallbackPayload,
    }

    /// <summary>
    /// THE PINNED DIAGNOSTIC: the internal metadata error of the shared structural check
    /// (<c>ExpectPreparedSequenceBuiltinSuffixArgAt</c>; Lean <c>expectPreparedSequenceBuiltinSuffixArgAt</c>), the
    /// same text on both engines, with no span.
    /// </summary>
    private static EvalError Diagnostic(BuiltinId builtin, Shape shape)
    {
        var name = builtin == BuiltinId.map ? "map" : "filter";
        var detail = shape switch
        {
            Shape.NoCallbackSlot => "expected suffix argument 1 to have metadata kind algorithm",
            Shape.ValueSlot => $"expected suffix argument 1 ({Slot(builtin)}) to have metadata kind algorithm, but found value",
            Shape.WholeNumberSlot => $"expected suffix argument 1 ({Slot(builtin)}) to have metadata kind algorithm, but found whole-number value",
            Shape.MissingControl or Shape.ExtraControl => "mismatched suffix arguments",
            Shape.ValueControl or Shape.MissingCallbackPayload => $"prepared suffix argument 1 ({Slot(builtin)}) did not match metadata kind algorithm",
            Shape.WrongFurtherControl => "prepared suffix argument 2 (further) did not match metadata kind whole-number value",
            Shape.EagerFurtherControl => "prepared suffix argument 2 (further) did not match metadata kind value",
            Shape.MissingFurtherCallbackPayload => "prepared suffix argument 2 (further) did not match metadata kind algorithm",
            _ => throw new ArgumentOutOfRangeException(nameof(shape)),
        };
        return new EvalError.WithContext($"internal sequence metadata for {name} {detail}", new EvalError.BadArity());
    }

    /// <summary>
    /// Builds <paramref name="builtin"/>'s stage over <paramref name="collection"/> with the malformed controls of
    /// <paramref name="shape"/>. Where the shape holds a callback, it is a COUNTING cell over a callback that fails at
    /// every item.
    /// </summary>
    private static Task<EvalResult<Evaluator.CountedResult>> BuildMalformed(Run run, BuiltinId builtin, Shape shape, Result collection, CountingCallback callback)
        => shape switch
        {
            Shape.NoCallbackSlot => run.ApplyWith(builtin, Declaring(), Supplied(collection)),
            Shape.ValueSlot => run.ApplyWith(
                builtin, Declaring(new SequenceBuiltinSuffixArgDescriptor(Slot(builtin), SequenceBuiltinSuffixArgKind.Value)), Supplied(collection), Supplied(new Result.Atom(7))),
            Shape.WholeNumberSlot => run.ApplyWith(
                builtin, Declaring(new SequenceBuiltinSuffixArgDescriptor(Slot(builtin), SequenceBuiltinSuffixArgKind.WholeNumber)), Supplied(collection), Supplied(new Result.Atom(2))),
            Shape.MissingControl => run.BuildOver(builtin, Controls(), collection),
            Shape.ExtraControl => run.BuildOver(builtin, Controls(CallbackControl(callback.Cell), CallbackControl(callback.Cell)), collection),
            Shape.ValueControl => run.BuildOver(builtin, Controls(ValueControl(new Result.Atom(7))), collection),
            Shape.MissingCallbackPayload => run.ApplyWith(
                builtin, OwnMetadata(builtin), Supplied(collection), new Evaluator.ResolvedArgumentAlgorithm(null)),
            Shape.WrongFurtherControl => run.BuildOver(
                builtin, Controls(CallbackControl(callback.Cell), ValueControl(new Result.Atom(7))), collection,
                Declaring(new(Slot(builtin)), new("further", SequenceBuiltinSuffixArgKind.WholeNumber))),
            Shape.EagerFurtherControl => run.BuildOver(
                builtin, Controls(CallbackControl(callback.Cell), ValueControl(new Result.Atom(7))), collection,
                Declaring(new(Slot(builtin)), new("further", SequenceBuiltinSuffixArgKind.Value, Deferred: true))),
            Shape.MissingFurtherCallbackPayload => run.BuildOver(
                builtin, Controls(CallbackControl(callback.Cell), CallbackControl(null)), collection,
                Declaring(new(Slot(builtin)), new("further"))),
            _ => throw new ArgumentOutOfRangeException(nameof(shape)),
        };

    private static void AssertRefused(BuiltinId builtin, Shape shape, EvalResult<Evaluator.CountedResult> built)
    {
        Assert.True(built.IsError, built.IsOk ? $"The construction returned {built.Value.Value}." : null);
        Assert.Equal(Diagnostic(builtin, shape), built.Error);
    }

    // ── The sources ───────────────────────────────────────────────────────────────────────────────

    /// <summary>The inputs every malformed row is built over.</summary>
    public enum Source
    {
        /// <summary>The ordinary list <c>[1, 2]</c>.</summary>
        Ordinary,

        /// <summary>The empty list: a known-empty input.</summary>
        OrdinaryEmpty,

        /// <summary>The PENDING list <c>filter([1, 2], KeepAll)</c>, none of whose candidates is judged.</summary>
        Pending,

        /// <summary>The pending list <c>filter([1, 2], RejectAll)</c> after <c>count</c>: discovered to be empty, so known-empty.</summary>
        PendingEmpty,
    }

    private static async Task<Result> Build(Run run, Source source)
    {
        var ordinary = new Result.ListValue([new Result.Atom(1), new Result.Atom(2)]);
        switch (source)
        {
            case Source.Ordinary:
                return ordinary;
            case Source.OrdinaryEmpty:
                return new Result.ListValue([]);
            case Source.Pending:
                return await run.Stage(BuiltinId.filter, ordinary, HandBuilt(KeepAll()));
            case Source.PendingEmpty:
                {
                    var none = await run.Stage(BuiltinId.filter, ordinary, HandBuilt(RejectAll()));
                    var counted = await run.Read(BuiltinId.count, none);
                    Assert.True(counted.IsOk);
                    Assert.Equal(0m, Assert.IsType<Result.Atom>(counted.Value.Value).Value);
                    return none;
                }
            default:
                throw new ArgumentOutOfRangeException(nameof(source));
        }
    }

    public static TheoryData<bool, Shape> MalformedRows()
    {
        var rows = new TheoryData<bool, Shape>();
        foreach (var asynchronous in new[] { false, true })
            foreach (var shape in Enum.GetValues<Shape>())
                rows.Add(asynchronous, shape);
        return rows;
    }

    public static TheoryData<bool, bool> Routes => new()
    {
        { false, false },
        { true, false },
        { false, true },
        { true, true },
    };

    private static EvalError Innermost(EvalError error)
    {
        while (error is EvalError.WithContext context)
            error = context.Inner;
        return error;
    }

    private static void AssertAtom(decimal expected, EvalResult<Evaluator.CountedResult> outcome)
    {
        Assert.True(outcome.IsOk, outcome.IsError ? outcome.Error.ToString() : null);
        Assert.Equal(expected, Assert.IsType<Result.Atom>(outcome.Value.Value).Value);
    }

    private static void AssertDivByZero(EvalResult<Evaluator.CountedResult> outcome)
    {
        Assert.True(outcome.IsError, outcome.IsOk ? outcome.Value.Value.ToString() : null);
        Assert.IsType<EvalError.DivByZero>(Innermost(outcome.Error));
    }

    // ── The construction refuses malformed controls ──────────────────────────────────────────────

    [Theory]
    [MemberData(nameof(MalformedRows))]
    public async Task MalformedControls_AreRefusedByTheConstruction_OverEveryInput(bool asynchronous, Shape shape)
    {
        foreach (var builtin in new[] { BuiltinId.map, BuiltinId.filter })
        {
            foreach (var source in Enum.GetValues<Source>())
            {
                var run = new Run(asynchronous);
                var collection = await Build(run, source);
                var callback = new CountingCallback(AlwaysFails(), run.Ctx);

                // The stage is never read: the construction itself is refused, with the pinned diagnostic, whether the
                // input is empty or not.
                AssertRefused(builtin, shape, await BuildMalformed(run, builtin, shape, collection, callback));

                // Nothing was used: the callback was neither projected nor demanded …
                Assert.Equal(0, callback.Projections);
                Assert.Equal(0, callback.ValueDemands);
                // … and a pending input judged no candidate.
                if (source == Source.Pending)
                {
                    var positions = ((Result.ListValue)collection).Lazy!;
                    Assert.Equal(0, positions.Discovered);
                    Assert.False(positions.IsExhausted);
                }
            }
        }
    }

    // ── … before a competing failure of the first item ───────────────────────────────────────────

    [Theory]
    [MemberData(nameof(MalformedRows))]
    public async Task TheRefusal_PrecedesAFirstItemThatWouldFail(bool asynchronous, Shape shape)
    {
        foreach (var builtin in new[] { BuiltinId.map, BuiltinId.filter })
        {
            foreach (var pending in new[] { false, true })
            {
                var run = new Run(asynchronous);
                // The input's FIRST ITEM fails when it is demanded: the ordinary list `map([1, 2], G)`, whose first
                // position is G(1), or the pending list `filter([1, 2], G)`, whose first candidate's verdict is G(1).
                var inputCallback = new CountingCallback(AlwaysFails(), run.Ctx);
                var input = await run.Stage(pending ? BuiltinId.filter : BuiltinId.map,
                    new Result.ListValue([new Result.Atom(1), new Result.Atom(2)]), inputCallback.Argument);
                var callback = new CountingCallback(AlwaysFails(), run.Ctx);

                // The metadata diagnostic wins: the input's first item was never demanded …
                AssertRefused(builtin, shape, await BuildMalformed(run, builtin, shape, input, callback));
                Assert.Equal(0, inputCallback.Projections);
                var positions = ((Result.ListValue)input).Lazy!;
                if (pending)
                    Assert.Equal(0, positions.Discovered);
                else
                    Assert.Null(positions.PeekSlot(0));
                // … and the stage's callback neither.
                Assert.Equal(0, callback.Projections);

                // With a VALID control the same input builds the stage, and the first item's failure arrives at the
                // FIRST DEMAND.
                var valid = await run.Stage(builtin, input, HandBuilt(builtin == BuiltinId.map ? Callback(new Expr.Num(7)) : KeepAll()));
                Assert.Equal(0, inputCallback.Projections);
                AssertDivByZero(await run.Read(BuiltinId.first, valid));
                Assert.Equal(1, inputCallback.Projections);
            }
        }
    }

    // ── A valid control keeps the stage lazy ─────────────────────────────────────────────────────

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public async Task ValueOnlyCallbackCell_BuildsTheStage_AndReportsNotAnAlgorithmOnDemand(bool asynchronous)
    {
        foreach (var builtin in new[] { BuiltinId.map, BuiltinId.filter })
        {
            var run = new Run(asynchronous);
            var input = await Build(run, Source.Ordinary);
            var callback = Supplied(new Result.Atom(7));

            var stage = await run.Stage(builtin, input, callback);
            var demanded = await run.Read(BuiltinId.first, stage);

            Assert.True(demanded.IsError);
            var error = Assert.IsType<EvalError.NotAnAlgorithm>(Innermost(demanded.Error));
            Assert.Equal(Evaluator.InvokingSlotRoles.Of(builtin), error.Description);
        }
    }

    [Theory]
    [MemberData(nameof(Routes))]
    public async Task AValidSlotWhoseCallbackFailsLater_BuildsTheStage_AndTheFirstItemStaysReadable(bool asynchronous, bool pending)
    {
        foreach (var builtin in new[] { BuiltinId.map, BuiltinId.filter })
        {
            var run = new Run(asynchronous);
            var input = await Build(run, pending ? Source.Pending : Source.Ordinary);
            var callback = new CountingCallback(FailsAtTheSecondItem(builtin), run.Ctx);

            // The same hand-built-metadata seam as the malformed rows, with the builtin's OWN metadata: the controls are
            // well formed, so the construction builds the stage and uses nothing.
            var built = await run.ApplyWith(builtin, OwnMetadata(builtin), Supplied(input), callback.Argument);
            Assert.True(built.IsOk, built.IsError ? built.Error.ToString() : null);
            var stage = Assert.IsType<Result.ListValue>(built.Value.Value);
            Assert.NotNull(stage.Lazy);
            Assert.Equal(0, callback.Projections);

            // The first demand: F(1) = 10, or the first match 1 — the second candidate's verdict is not needed.
            AssertAtom(builtin == BuiltinId.map ? 10 : 1, await run.Read(BuiltinId.first, stage));
            Assert.Equal(1, callback.Projections);
            // A later demand reaches the second item and exposes its failure; the first stays readable.
            AssertDivByZero(await run.Read(BuiltinId.last, stage));
            AssertAtom(builtin == BuiltinId.map ? 10 : 1, await run.Read(BuiltinId.first, stage));
            Assert.Equal(1, callback.Projections);
            Assert.Equal(0, callback.ValueDemands);
        }
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public async Task AValidControlOverAnEmptyInput_SucceedsWithoutUsingTheCallback(bool asynchronous)
    {
        foreach (var builtin in new[] { BuiltinId.map, BuiltinId.filter })
        {
            foreach (var source in new[] { Source.OrdinaryEmpty, Source.PendingEmpty })
            {
                var run = new Run(asynchronous);
                var input = await Build(run, source);
                var callback = new CountingCallback(AlwaysFails(), run.Ctx);

                var supplied = await run.ApplyWith(builtin, OwnMetadata(builtin), Supplied(input), callback.Argument);
                Assert.True(supplied.IsOk, supplied.IsError ? supplied.Error.ToString() : null);
                Assert.Empty(Assert.IsType<Result.ListValue>(supplied.Value.Value).Items);
                Assert.Equal(0, callback.Projections);

                // A callback without a cell, likewise: it would fail on any item.
                var handBuilt = await run.ApplyWith(builtin, OwnMetadata(builtin), Supplied(input), HandBuilt(AlwaysFails()));
                Assert.True(handBuilt.IsOk, handBuilt.IsError ? handBuilt.Error.ToString() : null);
                Assert.Empty(Assert.IsType<Result.ListValue>(handBuilt.Value.Value).Items);
            }
        }
    }

    /// <summary>
    /// The check is the shared structural one: metadata that declares a FURTHER slot with its own control is no
    /// descriptor/control mismatch, so the stage is built, invokes the control of the first slot and ignores the other,
    /// as each step did before (Lean: <c>SuppliedCallbackCells.Forged.current_builds</c>).
    /// </summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public async Task FurtherDeclaredSlotsWithTheirControls_AreNoMismatch(bool asynchronous)
    {
        var run = new Run(asynchronous);
        var first = new CountingCallback(Reciprocal(), run.Ctx);
        var further = new CountingCallback(AlwaysFails(), run.Ctx);
        var metadata = Declaring(new("mapper"), new("further"));

        var built = await run.ApplyWith(BuiltinId.map, metadata,
            Supplied(new Result.ListValue([new Result.Atom(1), new Result.Atom(2)])), first.Argument, further.Argument);
        Assert.True(built.IsOk, built.IsError ? built.Error.ToString() : null);

        AssertAtom(10, await run.Read(BuiltinId.first, built.Value.Value));
        Assert.Equal((1, 0), (first.Projections, further.Projections));
    }
}
