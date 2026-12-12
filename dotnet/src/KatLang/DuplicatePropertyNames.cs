using KatLang.Evaluation;

namespace KatLang;

/// <summary>
/// <b>THE DUPLICATE NAME RULE</b> (owner decision of 2026-12-10, option A-1) of a submitted program: every LEVEL of
/// the program declares a name ONCE. A level is the declaration list of an algorithm (an alias's own declarations
/// included) or of a host-supplied parent scope (<see cref="ScopeCtx"/>). A program in which any level declares a name
/// twice is refused before any row runs, with <see cref="EvalError.DuplicateProperty"/> for the first repeated name:
/// no tick is charged, no host operation runs and nothing is published.
/// <para><b>Every level, read or not.</b> The rule judges the whole submitted graph once, at admission: nested and
/// never-entered bodies, the bodies of clauses no call selects, an alias's own declarations, opened providers and
/// every host-supplied parent level. Visibility takes no part: two declarations of one name are a duplicate whatever
/// mix of public and private they are. No lookup judges duplicates afterwards: member selection, the structural parent
/// search, an <c>open</c> target's steps and body entry all read levels that declare each name once.</para>
/// <para><b>The verdict.</b> The first level, in input traversal order, that holds a duplicate — a level, its
/// <c>open</c> targets, its declarations, its rows (an alias's target, a family's branch bodies), then its parent
/// scope — and in that level the first declaration, in declaration order, whose name an earlier declaration already
/// has (<see cref="DuplicateNameScan"/>). The error names that declaration and is positioned
/// at it when the tree records where it was written (<see cref="Property.FirstDeclarationSpan"/>). A host-built list
/// can hold nameless properties; a second one is a duplicate like any repeated name. A clause family is ONE
/// declaration of its name, however many clauses it has.</para>
/// <para><b>Order.</b> Among the admission checks the rule comes after the structural preflight and the one
/// declaration rule (<see cref="WrittenDeclarations"/>), and before the validation walk, so it wins against every
/// violation the walk reports. It comes before every run-time error: a program whose first row fails is refused for a
/// duplicate in a level no row reads. Lean: <c>duplicateNameViolation?</c> over <c>declarationOccurrencesExpr</c>, applied
/// by <c>checkProgramAdmission</c> after the host token check, the one declaration rule (<c>declarationViolation?</c>)
/// and the internal operation rule, and before the walk.</para>
/// <para><b>Bodies produced later.</b> A deferred module region's body does not exist at admission: the placeholder
/// contributes only its parent scope here, and the materialized body is held to the rule by the run that consumes it,
/// before the evaluator enters it (<see cref="DeferredBodyAdmission"/>). The evaluator builds no declaration list of
/// its own, and a host operation's name is added to a prelude that admits no repeated name
/// (<see cref="HostOperations"/>).</para>
/// <para><b>Work.</b> The admission walk asks every level it visits (<see cref="LevelHoldsDuplicate"/>), so a program
/// that holds the rule pays no traversal of its own for it; for a caller without that walk — the public validation
/// entry — the declaration scan, which visits the same levels, asks them
/// (<see cref="WrittenDeclarations.FindFirstConflictAskingLevels"/>).
/// Each list is decided by THE duplicate name scan
/// (<see cref="DuplicateNameScan"/>): linear in its names, and without a heap allocation when it repeats none. A list
/// longer than <see cref="AlgorithmAccessors.LinearDuplicatePropertyScanLimit"/> names is decided once per run
/// (<see cref="PropertyBindingIndexCache.FirstDuplicate(IReadOnlyList{Property}, ref DuplicateScanWork)"/>), so the
/// work is linear in the declared names however many views share a list. Only a program the walk found a duplicate in
/// is traversed again, in input order, for the verdict, and that traversal reads the verdicts the walk stored: no
/// list is decided twice in one admission.</para>
/// <para><b>Cancellation.</b> The names a cancellable run's admission reads are counted, with the edges of the walk
/// that asks, towards the next reading of its token (<see cref="DuplicateScanWork"/>): at most
/// <see cref="AstStructuralPreflight.CancellationCheckpointEdges"/> reads between two readings, however long a list
/// is.</para>
/// </summary>
internal static class DuplicatePropertyNames
{
    /// <summary>
    /// The first declaration, in input traversal order, whose name an earlier declaration of its level already has
    /// (<see cref="PreEvaluationAstViolation.DuplicateProperty"/>; Lean: <c>duplicateNameViolation?</c>), or null. The
    /// scan visits each node once: a level reached again was already judged. <paramref name="bindings"/> is the run's
    /// per-list verdict table (a private one when the caller has no run); <paramref name="work"/> is the asker's
    /// cancellation countdown. <paramref name="levelsDecided"/> says the run already asked every level this scan can
    /// reach through <paramref name="bindings"/> — the admission walk did
    /// (<see cref="AstStructuralPreflight.AdmittedProgramFacts.RepeatedNamesDecided"/>), the algorithm body scan did,
    /// or the checks of a deferred body's admission did: the scan then reads each level's stored verdict
    /// (<see cref="PropertyBindingIndexCache.DecidedFirstDuplicate"/>) and decides no list again.
    /// </summary>
    internal static PreEvaluationAstViolation.DuplicateProperty? FindFirst(
        object root, ValidationWork? work, int nodeCountHint = 0, PropertyBindingIndexCache? bindings = null,
        bool levelsDecided = false)
    {
        if (bindings is null)
        {
            // A private table holds no verdict of an earlier walk.
            bindings = new PropertyBindingIndexCache();
            levelsDecided = false;
        }

        var scanWork = new DuplicateScanWork(work?.CancellationToken ?? default);
        var visited = new HashSet<object>(nodeCountHint, ReferenceEqualityComparer.Instance);
        var pending = new Stack<object>();
        pending.Push(root);
        while (pending.TryPop(out var node))
        {
            work?.Step();
            if (!visited.Add(node))
                continue;

            switch (node)
            {
                case Expr expr:
                    var count = 0;
                    while (AstStructuralPreflight.TryGetExprChild(expr, count, out _))
                    {
                        work?.Step();
                        count++;
                    }
                    while (--count >= 0)
                    {
                        work?.Step();
                        AstStructuralPreflight.TryGetExprChild(expr, count, out var child);
                        pending.Push(child);
                    }
                    break;
                case OutputBundle bundle:
                    PushExpressions(pending, bundle, work);
                    break;
                case ScopeCtx scope:
                    // Lean `declarationOccurrencesScope`: the level, its opens, its declarations, then its parent.
                    if (FirstDuplicateOf(scope.Properties, bindings, levelsDecided, ref scanWork) is { } repeatedInScope)
                        return new(repeatedInScope.Name, repeatedInScope.FirstDeclarationSpan);
                    if (scope.Parent is { } outer)
                        pending.Push(outer);
                    PushProperties(pending, scope.Properties, work);
                    PushExpressions(pending, scope.Opens, work);
                    break;
                case Algorithm algorithm:
                    // Lean `declarationOccurrencesAlgorithm`: the level, its opens, its declarations, its rows (an
                    // alias's target, a family's branch bodies), then its parent.
                    if (algorithm.Parent is { } parent)
                        pending.Push(parent);
                    // A deferred placeholder's body is judged when it is materialized (DeferredBodyAdmission).
                    if (algorithm.DeferredRegion is not null)
                        break;
                    if (FirstDuplicateOf(algorithm.Properties, bindings, levelsDecided, ref scanWork) is { } repeated)
                        return new(repeated.Name, repeated.FirstDeclarationSpan);

                    switch (algorithm)
                    {
                        case Algorithm.User user:
                            PushExpressions(pending, user.Output, work);
                            break;
                        case Algorithm.Alias alias:
                            pending.Push(alias.Target);
                            break;
                        case Algorithm.Conditional family:
                            for (var index = family.Branches.Count - 1; index >= 0; index--)
                            {
                                work?.Step();
                                pending.Push(family.Branches[index].Body);
                            }
                            break;
                        case Algorithm.Builtin:
                            break;
                    }
                    PushProperties(pending, algorithm.Properties, work);
                    PushExpressions(pending, algorithm.Opens, work);
                    break;
            }
        }
        return null;
    }

    // One level's verdict for the ordered scan: read when the run already asked the level, otherwise decided.
    private static Property? FirstDuplicateOf(
        IReadOnlyList<Property> properties, PropertyBindingIndexCache bindings, bool levelsDecided, ref DuplicateScanWork work)
        => properties.Count <= 1 ? null
            : levelsDecided ? bindings.DecidedFirstDuplicate(properties)
            : bindings.FirstDuplicate(properties, ref work);

    /// <summary>
    /// Whether <paramref name="node"/> is a level that declares a name twice: an algorithm that is no deferred
    /// placeholder, or a host-supplied parent scope, asked through the run's per-list verdict table
    /// (<see cref="PropertyBindingIndexCache.FirstDuplicate(IReadOnlyList{Property}, ref DuplicateScanWork)"/>), which
    /// stores the verdict of every list that repeats a name. The admission walk asks it of every node it visits:
    /// a complete walk that answers no everywhere PROVES the graph holds the rule
    /// (<see cref="AstStructuralPreflight.AdmittedProgramFacts.DeclaresEachNameOnce"/>), and one that met a duplicate
    /// requires the ordered scan (<see cref="FindFirst"/>) for the verdict, which reads what this stored
    /// (<see cref="AstStructuralPreflight.AdmittedProgramFacts.RepeatedNamesDecided"/>). <paramref name="work"/> is
    /// the walk's cancellation countdown, which the names read share with its edges.
    /// </summary>
    internal static bool LevelHoldsDuplicate(object node, PropertyBindingIndexCache bindings, ref DuplicateScanWork work)
    {
        var properties = node switch
        {
            Algorithm { DeferredRegion: null } algorithm => algorithm.Properties,
            ScopeCtx scope => scope.Properties,
            _ => null,
        };
        return properties is not null && ListHoldsDuplicate(properties, bindings, ref work);
    }

    /// <summary>
    /// <see cref="LevelHoldsDuplicate"/> for an asker that holds the level's declaration list: an algorithm that is
    /// no deferred placeholder, or a host-supplied parent scope.
    /// </summary>
    internal static bool ListHoldsDuplicate(
        IReadOnlyList<Property> properties, PropertyBindingIndexCache bindings, ref DuplicateScanWork work)
        => properties.Count > 1 && bindings.FirstDuplicate(properties, ref work) is not null;

    private static void PushExpressions(Stack<object> pending, IReadOnlyList<Expr> expressions, ValidationWork? work)
    {
        for (var index = expressions.Count - 1; index >= 0; index--)
        {
            work?.Step();
            pending.Push(expressions[index]);
        }
    }

    private static void PushProperties(Stack<object> pending, IReadOnlyList<Property> properties, ValidationWork? work)
    {
        for (var index = properties.Count - 1; index >= 0; index--)
        {
            work?.Step();
            pending.Push(properties[index].Value);
        }
    }
}
