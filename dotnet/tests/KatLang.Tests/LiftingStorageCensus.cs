namespace KatLang.Tests;

/// <summary>
/// What implicit-argument resolution ADDED to a program, counted by reference identity: every object counted here is
/// reachable from the resolved tree and absent from the detected one it was resolved from. The count reads no production
/// counter, so a charge the resolver computes from its own counters can be compared with what it really built. A shared
/// object is counted once however many places hold it, and a fresh array that holds shared objects is still counted.
/// </summary>
internal sealed class LiftingStorageCensus
{
    private readonly HashSet<object> _written = new(ReferenceEqualityComparer.Instance);
    private readonly HashSet<object> _seen = new(ReferenceEqualityComparer.Instance);

    /// <summary>Synthesized argument bundles (a composed bundle's head and its shared tail are two).</summary>
    public int Bundles { get; private set; }

    /// <summary>The bundles' own argument positions.</summary>
    public int OuterPositions { get; private set; }

    /// <summary>Argument positions inside the sequences and lists rebuilt below the bundles' own positions.</summary>
    public int NestedPositions { get; private set; }

    /// <summary>New argument expressions; a re-spread is two, the spread and the binding it reads.</summary>
    public int ArgumentNodes { get; private set; }

    /// <summary>Signature templates, a composed owner signature's head included as one of its own.</summary>
    public int Templates { get; private set; }

    /// <summary>The templates' own top-level pattern positions.</summary>
    public int TemplatePatterns { get; private set; }

    /// <summary>Captures inside the structural groups of each template's own positions, per template that holds them.</summary>
    public int NestedCaptures { get; private set; }

    /// <summary>Copied structural groups: new group records, wherever they stand.</summary>
    public int Groups { get; private set; }

    /// <summary>The copied groups' own item positions.</summary>
    public int GroupItems { get; private set; }

    /// <summary>The copied groups' item positions, in ledger slots of eight references each, rounded up per group.</summary>
    public int GroupItemSlots { get; private set; }

    public static LiftingStorageCensus Of(Algorithm detected, Algorithm resolved)
    {
        var census = new LiftingStorageCensus();
        census.Visit(detected, written: true);
        census._seen.Clear();
        census.Visit(resolved, written: false);
        return census;
    }

    private void Visit(Algorithm root, bool written)
    {
        var pending = new Stack<object>();
        pending.Push(root);
        while (pending.TryPop(out var node))
        {
            if (!_seen.Add(node))
                continue;
            if (written)
                _written.Add(node);
            switch (node)
            {
                case Algorithm.User user:
                    foreach (var property in user.Properties) pending.Push(property.Value);
                    foreach (var open in user.Opens) pending.Push(open);
                    foreach (var row in user.Output) pending.Push(row);
                    Signature(user.ParameterPatterns, written);
                    break;
                case Algorithm.Conditional conditional:
                    foreach (var branch in conditional.Branches) pending.Push(branch.Body);
                    break;
                case Expr.Call call:
                    pending.Push(call.Function);
                    if (written)
                    {
                        _written.Add(call.Args);
                        foreach (var argument in call.Args) pending.Push(argument);
                    }
                    else
                    {
                        Bundle(call.Args);
                    }

                    break;
                case Expr.Binary binary:
                    pending.Push(binary.Left);
                    pending.Push(binary.Right);
                    break;
                case Expr.AlgorithmExpr block:
                    pending.Push(block.Algorithm);
                    break;
                case Expr.SequenceSpread spread:
                    pending.Push(spread.Operand);
                    break;
                case Expr.ListLiteral list:
                    foreach (var item in list.Items) pending.Push(item);
                    break;
                case Expr.Capture capture:
                    foreach (var item in capture.Body) pending.Push(item);
                    break;
                case Expr.Index index:
                    pending.Push(index.Target);
                    foreach (var selector in index.Selectors) pending.Push(selector);
                    break;
                case Expr.Num or Expr.Param or Expr.Resolve or Expr.EmptySequence:
                    break;
                default:
                    throw new InvalidOperationException($"The census does not count {node.GetType().Name}.");
            }
        }
    }

    private void Bundle(OutputBundle bundle)
    {
        if (_written.Contains(bundle) || !_seen.Add(bundle))
            return;
        Bundles++;
        OuterPositions += bundle.Head.Count;
        foreach (var argument in bundle.Head)
            Argument(argument);
        if (bundle.Tail is { } tail)
            Bundle(tail);
    }

    private void Argument(Expr argument)
    {
        if (_written.Contains(argument) || !_seen.Add(argument))
            return;
        ArgumentNodes++;
        switch (argument)
        {
            case Expr.Param or Expr.EmptySequence:
                break;
            case Expr.SequenceSpread spread:
                Argument(spread.Operand);
                break;
            case Expr.ListLiteral list:
                Nested(list.Items);
                break;
            case Expr.Capture capture:
                Nested(capture.Body);
                break;
            default:
                throw new InvalidOperationException($"The census does not count a synthesized {argument.GetType().Name}.");
        }
    }

    private void Nested(OutputBundle items)
    {
        if (!_seen.Add(items))
            return;
        NestedPositions += items.Count;
        foreach (var item in items)
            Argument(item);
    }

    private void Signature(IReadOnlyList<ParameterPattern> patterns, bool written)
    {
        if (written || patterns is not ImplicitSignatureTemplate template)
        {
            foreach (var pattern in patterns)
                Pattern(pattern, written);
            return;
        }

        if (!_seen.Add(template))
            return;
        Templates++;
        TemplatePatterns += template.Head.Count;
        NestedCaptures += ParameterPattern.FlattenCaptures([.. template.Head.Where(static pattern => pattern is not CaptureParameterPattern)]).Count;
        foreach (var pattern in template.Head)
            Pattern(pattern, written: false);
        if (template.Tail is { } tail)
            Signature(tail, written: false);
    }

    private void Pattern(ParameterPattern pattern, bool written)
    {
        if (written)
            _written.Add(pattern);
        if (ParameterPattern.StructuralItems(pattern) is not { } items)
            return;
        if (!written)
        {
            if (_written.Contains(pattern) || !_seen.Add(pattern))
                return;
            Groups++;
            GroupItems += items.Count;
            GroupItemSlots += (items.Count + 7) / 8;
        }

        foreach (var item in items)
            Pattern(item, written);
    }

    /// <summary>An argument list as a programmer would write it: <c>a, (b, c), [d, rest*]</c>.</summary>
    public static string Written(IEnumerable<Expr> arguments) => string.Join(", ", arguments.Select(static argument => argument switch
    {
        Expr.Param param => param.Name,
        Expr.SequenceSpread spread => Written([spread.Operand]) + "*",
        Expr.Capture capture => "(" + Written(capture.Body) + ")",
        Expr.ListLiteral list => "[" + Written(list.Items) + "]",
        Expr.EmptySequence => "()",
        _ => throw new InvalidOperationException($"No synthesized argument is a {argument.GetType().Name}."),
    }));

    /// <summary>A parameter list as a programmer would write it: <c>a, (b, c), [d, *rest]</c>.</summary>
    public static string Written(IEnumerable<ParameterPattern> patterns)
        => string.Join(", ", patterns.Select(static pattern => pattern.DisplayName));
}

/// <summary>
/// One resolution of a program that parsed cleanly: the detected and the resolved tree, the traversal observations, the
/// admitting operation's ledger with what RESOLUTION alone added to it, and the independent count of what it built.
/// </summary>
internal sealed record LiftingRun(
    Algorithm.User Detected,
    Algorithm.User Resolved,
    FrontEndTraversalObservations Observed,
    StaticQueryResourceBudget Ledger,
    long MetadataAdded,
    long WorkAdded)
{
    public LiftingStorageCensus Census { get; } = LiftingStorageCensus.Of(Detected, Resolved);

    /// <summary>The ledger slots lifting charged, as the resolver reports them.</summary>
    public long Charged => Observed.LiftingStorageUnitsCharged;

    public static LiftingRun Of(string source) => Of(SourceProvenance.ParseSyntaxValidRoot(source));

    public static LiftingRun Of(Algorithm.User syntax)
    {
        var detected = ParameterDetector.DetectPrevalidated(syntax);
        Assert.Empty(detected.Diagnostics);
        var ledger = detected.Operation!.Queries.Resources;
        var (metadata, work) = (ledger.MetadataUnits, ledger.WorkCharged);
        var observed = new FrontEndTraversalObservations();
        var diagnostics = new DiagnosticBag();
        var resolved = ImplicitArgumentResolver.ResolvePrevalidated(detected, observed, diagnostics);
        Assert.Empty(diagnostics);
        return new LiftingRun(Assert.IsType<Algorithm.User>(detected.Root), Assert.IsType<Algorithm.User>(resolved), observed, ledger,
            ledger.MetadataUnits - metadata, ledger.WorkCharged - work);
    }

    /// <summary>The detected tree of <paramref name="source"/>, for a resolution with its own operation (<see cref="Operation"/>).</summary>
    public static Algorithm.User Detect(string source) => Detect(SourceProvenance.ParseSyntaxValidRoot(source));

    /// <summary>The detected tree of <paramref name="syntax"/>, which can be a recovery tree: nothing here runs it.</summary>
    public static Algorithm.User Detect(Algorithm.User syntax)
    {
        var detected = ParameterDetector.DetectPrevalidated(syntax);
        Assert.Empty(detected.Diagnostics);
        return Assert.IsType<Algorithm.User>(detected.Root);
    }

    /// <summary>
    /// A real operation that admits <paramref name="input"/>, a name-resolved tree, with the limits it grants that tree
    /// except for the bounds given here: the production accounting over a ledger a test can make tight.
    /// </summary>
    public static StaticStructureOperation Operation(Algorithm input, long? storage = null, long? work = null, CancellationToken cancellationToken = default)
    {
        var prelude = BuiltinRegistry.CreateSemanticPreludeAlgorithm();
        var limits = StaticStructureAdmission.Measure(input, prelude).Limits;
        if (storage is { } slots)
            limits = limits with { MaxStorageUnits = slots };
        if (work is { } steps)
            limits = limits with { MaxEvaluations = steps };
        var operation = new StaticStructureOperation(input, limits, prelude, phase: StaticAstPhase.NameResolved, cancellationToken: cancellationToken);
        operation.RegisterNameResolvedInput(input);
        return operation;
    }

    public Algorithm.User Property(string name) => PropertyOf(Resolved, name);

    public static Algorithm.User PropertyOf(Algorithm owner, string name)
        => Assert.IsType<Algorithm.User>(owner.Properties.Single(property => property.Name == name).Value);

    /// <summary>The arguments of the one call an algorithm's single <c>callee + operand</c> or bare row makes.</summary>
    public static OutputBundle ArgumentsOf(Algorithm.User reader) => Assert.Single(reader.Output) switch
    {
        Expr.Call call => call.Args,
        Expr.Binary { Left: Expr.Call call } => call.Args,
        var row => throw new InvalidOperationException($"The reader's row is a {row.GetType().Name}, not a call."),
    };
}

/// <summary>
/// A structural group's item list that reports every read, so a test can tell which passes read the group and what the
/// operation's ledger held when they did.
/// </summary>
internal sealed class CountedPatternItems(IReadOnlyList<ParameterPattern> items) : IReadOnlyList<ParameterPattern>
{
    public int Reads { get; set; }

    public Action<int>? OnRead { get; set; }

    public int Count => items.Count;

    public ParameterPattern this[int index]
    {
        get
        {
            Reads++;
            OnRead?.Invoke(index);
            return items[index];
        }
    }

    public IEnumerator<ParameterPattern> GetEnumerator()
    {
        for (var i = 0; i < Count; i++)
            yield return this[i];
    }

    System.Collections.IEnumerator System.Collections.IEnumerable.GetEnumerator() => GetEnumerator();

    /// <summary>
    /// <paramref name="input"/> with the innermost first group of <paramref name="callee"/> over a list that reports its
    /// reads: <c>F((a, b))</c>'s own group, and the third of <c>F([[[a]]])</c>.
    /// </summary>
    public static (Algorithm.User Input, CountedPatternItems Items) In(Algorithm.User input, string callee)
    {
        CountedPatternItems? counted = null;
        var written = LiftingRun.PropertyOf(input, callee);
        var replaced = written with { ParameterPatterns = [Counted(written.ParameterPatterns[0]), .. written.ParameterPatterns.Skip(1)] };
        return (input with
        {
            Properties = [.. input.Properties.Select(property => property.Name == callee ? property with { Value = replaced } : property)],
        }, counted!);

        ParameterPattern Counted(ParameterPattern group)
        {
            var groupItems = ParameterPattern.StructuralItems(group)!;
            if (groupItems is [var only] && ParameterPattern.StructuralItems(only) is not null)
                return ParameterPattern.WithStructuralItems(group, [Counted(only)]);
            counted = new CountedPatternItems(groupItems);
            return ParameterPattern.WithStructuralItems(group, counted);
        }
    }

    /// <summary>
    /// One pass reading the item a <see cref="GroupWalks"/> watches: what the ledger held, how much of that beyond the
    /// metadata it keeps, the most it had held, and how many argument bundles existed.
    /// </summary>
    public sealed record Walk(long Storage, long BeyondMetadata, long Peak, long Bundles, long Work);

    /// <summary>
    /// The passes of one resolution that read the group, in order. The argument builder is the last one before the first
    /// bundle exists, and what it holds beyond the pass before it is what it has reserved for that bundle.
    /// </summary>
    public sealed record GroupWalks(IReadOnlyList<Walk> All)
    {
        public int Builder { get; } = All.Count(static walk => walk.Bundles == 0) - 1;

        public long Reserved => All[Builder].BeyondMetadata - All[Builder - 1].BeyondMetadata;
    }

    /// <summary>Resolves <paramref name="input"/> with room for everything, watching the item at <paramref name="index"/>.</summary>
    public GroupWalks Walks(Algorithm.User input, int index)
    {
        var operation = LiftingRun.Operation(input);
        var ledger = operation.Queries.Resources;
        var observed = new FrontEndTraversalObservations();
        var walks = new List<Walk>();
        OnRead = read =>
        {
            if (read == index)
                walks.Add(new(ledger.StorageUnits, ledger.StorageUnits - ledger.MetadataUnits, ledger.PeakStorageUnits,
                    observed.ImplicitArgumentBundlesBuilt, ledger.WorkCharged));
        };
        _ = ImplicitArgumentResolver.ResolvePrevalidated(input, observed, structuralOperation: operation);
        OnRead = null;
        var found = new GroupWalks(walks);
        Assert.InRange(found.Builder, 1, walks.Count - 1);
        return found;
    }

    /// <summary>
    /// Resolves <paramref name="input"/> and cancels when the pass numbered <paramref name="at"/> reads the item at
    /// <paramref name="index"/>: the run stops with the token's own cancellation and publishes nothing. Returns its ledger
    /// and how many passes had read the item by then: the next charge stops the run, and a pass can read without charging.
    /// </summary>
    public (StaticQueryResourceBudget Ledger, int Walks) CancelAt(Algorithm.User input, int index, int at)
    {
        using var cancellation = new CancellationTokenSource();
        var operation = LiftingRun.Operation(input, cancellationToken: cancellation.Token);
        var walk = 0;
        OnRead = read =>
        {
            if (read == index && walk++ == at)
                cancellation.Cancel();
        };
        var error = Assert.ThrowsAny<OperationCanceledException>(
            () => ImplicitArgumentResolver.ResolvePrevalidated(input, structuralOperation: operation));
        OnRead = null;
        Assert.Equal(cancellation.Token, error.CancellationToken);
        Assert.Null(input.CompletedStructure);
        return (operation.Queries.Resources, walk);
    }
}
