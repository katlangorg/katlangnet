namespace KatLang;

/// <summary>
/// THE MARKED REFERENCE ROW. A Grace marker orders the parameters a body infers and changes nothing else (PAR-06). On the
/// one written row that can make a body a reference, `A = ~P`, it is therefore either valid, on an own input, which keeps
/// the body from being a reference whatever its row (<see cref="NoInputs"/>), or refused
/// (<see cref="DiagnosticCode.InvalidGraceMarker"/>), and then the recovered body is the reference `A = P`: detection strips
/// the marker and implicit-argument resolution completes the row that is left. Which of the two it is depends on what binds
/// the name, and that can depend on this very row. So the marker is never read past before its name is known to be bound.
/// </summary>
internal sealed partial class StaticStructureQueries
{
    // THE UNMARKED READING: the same queries over the same admitted source, reading every marked row as if the marker were a
    // space. Null until a marked row asks (ReadsPastMarker).
    private StaticStructureQueries? _unmarkedReading;
    private readonly bool _isUnmarkedReading;

    private StaticStructureQueries(StaticStructureQueries marked)
    {
        _isUnmarkedReading = true;
        _cancellationToken = marked._cancellationToken;
        _phase = marked._phase;
        _snapshot = marked._snapshot;
        Keys = marked.Keys;
        Root = marked.Root;
        _contexts = marked._contexts;
        _syntaxSources = marked._syntaxSources;
        _branchNames = marked._branchNames;
        AdmittedWithOutputSpreadMarkers = marked.AdmittedWithOutputSpreadMarkers;
        AdmittedWithDeferredRegions = marked.AdmittedWithDeferredRegions;
        BlocksInDeferredText = marked.BlocksInDeferredText;
        AdmittedWithSharedBodies = marked.AdmittedWithSharedBodies;
        Observations = marked.Observations;
        // One ledger: both readings are work of this operation.
        _engine = new(this, limits: marked._engine.Limits, resources: marked.Resources, cancellationToken: marked._cancellationToken);
    }

    /// <summary>Admission met a deferred placeholder (<see cref="StaticStructureOperation.HoldsDeferredRegions"/>).</summary>
    internal bool AdmittedWithDeferredRegions { get; set; }

    /// <summary>Blocks reached inside a loading clause during source admission.</summary>
    internal IReadOnlySet<Algorithm>? BlocksInDeferredText { get; set; }

    /// <summary>Admission met a body of the program at more than one place (<see cref="StaticStructureOperation.SharesProgramBodies"/>).</summary>
    internal bool AdmittedWithSharedBodies { get; set; }

    /// <summary>
    /// The row a body's reference shape is read from: <paramref name="row"/>, without its Grace marker when detection will
    /// refuse that (<see cref="ReadsPastMarker"/>). A marked row whose marker stays is a calculation, as every row is that is
    /// neither a name nor an argumentless member path.
    /// </summary>
    private Expr ReferenceRow(BodyContext context, Expr row)
        => row is Expr.Grace && row.UnwrapGraceOperand() is Expr.Resolve(var name) reference && ReadsPastMarker(context, name)
            ? reference : row;

    /// <summary>
    /// Whether an open structure follows the reference row <paramref name="row"/> (<see cref="StaticAliasTargets.IsStaticPath"/>):
    /// a member path whose head holds a marker, `A = ~Lib.Sub`, is the path without it when detection will refuse the marker.
    /// </summary>
    private bool IsStaticPathRow(BodyContext context, Expr row)
        => StaticAliasTargets.IsStaticPath(row)
            || row is Expr.DotCall { Args: null } path && MemberPathHead(path) is Expr.Resolve(var name) && ReadsPastMarker(context, name);

    /// <summary>
    /// Whether the marker on the reference row of <paramref name="context"/>, whose name is <paramref name="name"/>, is read
    /// past. Decided once per body, and never by these queries themselves: an answer that waited for them would leave
    /// undecided every walk through a row whose name that walk decides, where the marker, read as a calculation, ends it
    /// (`Cb = ~b`, where whether an outer level infers `b` depends on where a chain through `Cb` leads).
    /// <para>The question goes to the UNMARKED READING: is the name bound for the body before the body infers anything
    /// (<see cref="StaticQueryProjection.InferenceBinding"/>)? Missing is an own input, so the marker is valid. A fact left
    /// undecided is no binding either, and the row stays as written.</para>
    /// <para>A PROGRAM WHOSE MARKERS ARE ALL VALID KEEPS EVERY FACT. Take its facts with no marker read past. Every marked
    /// row's name is an own input there, so its body is no reference in either reading, and those facts also solve the
    /// unmarked reading's equations. The engine gives the least solution, which says at most what they say: no such name is
    /// bound. So no marker of that program is read past, and only a program with a refused marker reads one row otherwise.</para>
    /// </summary>
    private bool ReadsPastMarker(BodyContext context, string name)
    {
        // Only the raw source holds a marker detection has yet to judge.
        if (!context.AllowsInference) return false;
        // In both readings alike: the unmarked one must hold for the text of a clause nobody may select, too.
        if (context.IsProvisional) return context.ReadsPastMarker ??= IsRefusedBeforeSelection(context, name);
        if (_isUnmarkedReading) return true;
        if (context.ReadsPastMarker is { } known) return known;
        // This can run inside a computation, whose callback graph stays charged beside the other reading's.
        using var held = Resources.HoldCallback();
        var bound = (_unmarkedReading ??= new(this))
            .Get(Project(StaticQueryKind.Binding, context.Key, StaticQueryProjection.InferenceBinding, name)).Kind
                is StaticFactKind.Parameter or StaticFactKind.Declaration or StaticFactKind.Ambiguous;
        context.ReadsPastMarker = bound;
        return bound;
    }

    /// <summary>
    /// An inline open target starts at the prelude. Admission remembers whether it was written in a loading
    /// clause, so an unrelated pending clause cannot change recovery in the eager program. Where one body
    /// has several sites, or a materialization has no such site index, keep the provisional reading (MOD-10).
    /// </summary>
    private bool IsProvisionalOpenBlock(Algorithm body)
        => _snapshot is not null || AdmittedWithDeferredRegions && (AdmittedWithSharedBodies || BlocksInDeferredText?.Contains(body) == true);

    /// <summary>
    /// Whether detection refuses the marker of a loading clause's text BEFORE the clause is selected
    /// (<see cref="FixedVerdicts"/>) for a reason these queries already know: the text itself binds the name, by a
    /// declaration or a written parameter on the body's owner walk, which no module of the clause can change. The row of any
    /// other marker of the clause stays a calculation until the selection: read as a reference, it could charge the clause's
    /// family with a parameter, and so refuse a program nobody has found fault with. Detection may refuse such a marker before
    /// the selection too, on an opened name or an inferred parameter it finds fixed. It asks that of the facts these queries
    /// are still deciding, so they cannot read its answer. A program whose text holds one body at several places has no such
    /// verdict (<see cref="FixedVerdicts.Inspect"/>), nor has a selected clause, whose text was judged with the program.
    /// </summary>
    private bool IsRefusedBeforeSelection(BodyContext context, string name)
    {
        if (_snapshot is not null || AdmittedWithSharedBodies) return false;
        for (var level = context; ; level = ContextOf(level.Parent))
        {
            Resources.Metadata(0, cancellationToken: _cancellationToken);
            if (level.WrittenParameters.Contains(name) || level.Members.Declared(name) is not null) return true;
            if (level.Parent is null) return false;
        }
    }
}
