namespace KatLang;

/// <summary>
/// <b>THE ALGORITHM BODY RULE</b> (owner decision of 2026-12-08, option 4) of a submitted program: within one program,
/// one STANDALONE ALGORITHM declaration identity (<see cref="Algorithm.Declaration"/> of an <see cref="Algorithm.User"/>
/// or an <see cref="Algorithm.Conditional"/>) denotes ONE WRITTEN BODY. A <c>with</c> copy keeps its declaration, and
/// every identity the evaluator builds for a callable, a declaring level or a cached owner reads that declaration, so
/// two algorithms of one declaration whose bodies differ would let one stand for the other. The first such pair in
/// input order is refused before evaluation (<see cref="PreEvaluationAstViolation.AlgorithmBodyConflict"/>), and the
/// host author corrects it by constructing the changed algorithm anew (a fresh declaration).
/// <para><b>The written body.</b> The rule compares, in this order: the kind (an algorithm with output rows or a
/// clause family); for an algorithm with output rows its parameter patterns (their shapes, names and kinds, in order)
/// and its output rows (as written targets, <see cref="AliasDeclarationTargets.SameWrittenTarget"/>); for a clause
/// family its branches (each pattern's shape, names, kinds and literals, and a body that is the same declaration). A
/// block written in a row or a branch body is compared by its declaration, never by its contents: the nested
/// declaration is held to this rule on its own. Nothing is evaluated.</para>
/// <para><b>What is not the body.</b> An algorithm's opens and properties are the components of its VIEW: distinct
/// lists are distinct views of one declaration (<see cref="Evaluation.Caching.StructuralOwnerIdentity"/>), and a view
/// keeps the body. Its parent is its wiring: one algorithm runs under different parents, or with different arguments,
/// and returns different results. Front-end metadata takes no part either: source spans, whether a parameter list was
/// written (<see cref="Algorithm.User.HasExplicitParameterList"/>), inferred-parameter provenance, output-spreading
/// markers and completed lookup facts. Aliases are held to the alias declaration rule (FWD-03,
/// <see cref="AliasDeclarationTargets"/>), and a deferred placeholder (<see cref="Algorithm.DeferredRegion"/>), whose
/// body is unknown until it is materialized, contributes only its host parent.</para>
/// <para><b>Compiler output.</b> The source engine receives a tree directly from its front end and preserves its
/// rewrites: one written body that several binding regions reach (SHARED-GRAPH-1) is elaborated once per region,
/// and those context-specific elaborations keep its one identity. All submissions to the public prebuilt-AST
/// evaluator are compared, including trees the host obtained from the parser. Lean: <c>algorithmBodyViolation?</c>, the algorithm body half of
/// <c>declarationStructureViolation?</c>, applied by <c>checkProgramAdmission</c> after the declaration identity
/// rules and the internal step rule, which have no C# kind, and before the walk. Lean has no front end and judges
/// every program it receives; no program of its corpora holds two bodies of one declaration.</para>
/// </summary>
internal static class AlgorithmDeclarationBodies
{
    /// <summary>
    /// The first algorithm, in input traversal order, whose written body differs from the first algorithm of the same
    /// declaration (<see cref="PreEvaluationAstViolation.AlgorithmBodyConflict"/>; Lean: <c>algorithmBodyConflictIn?</c>
    /// over <c>structureOccurrencesExpr</c>), or null. The walk visits each node once: a node reached again holds only
    /// algorithms it already compared.
    /// </summary>
    internal static PreEvaluationAstViolation.AlgorithmBodyConflict? FindFirstConflict(
        Expr root, ValidationWork? work, int nodeCountHint = 0)
    {
        var visited = new HashSet<object>(nodeCountHint, ReferenceEqualityComparer.Instance);
        var first = new Dictionary<DeclarationIdentity, Algorithm>();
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
                    // Lean `structureOccurrencesScope`: its opens, its declarations, then its parent.
                    PushParent(pending, scope.Parent);
                    PushProperties(pending, scope.Properties, work);
                    PushExpressions(pending, scope.Opens, work);
                    break;
                case Algorithm algorithm:
                    // Lean `structureOccurrencesAlgorithm`: the algorithm itself, its opens, its declarations, its rows
                    // (an alias's target, a family's branch bodies), then its parent.
                    PushParent(pending, algorithm.Parent);
                    if (algorithm.DeferredRegion is not null)
                        break;
                    if (algorithm is Algorithm.User or Algorithm.Conditional && algorithm.Declaration is { } declaration)
                    {
                        if (!first.TryGetValue(declaration, out var earlier))
                            first.Add(declaration, algorithm);
                        else if (!ReferenceEquals(earlier, algorithm) && BodyDifference(earlier, algorithm, work) is { } field)
                            return new(field, earlier is Algorithm.Conditional);
                    }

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
                    }
                    PushProperties(pending, algorithm.Properties, work);
                    PushExpressions(pending, algorithm.Opens, work);
                    break;
            }
        }
        return null;
    }

    /// <summary>
    /// The first part of the written body in which <paramref name="next"/> differs from <paramref name="first"/>, two
    /// standalone algorithms of one declaration, in the rule's order: the kind, the parameter patterns, the output
    /// rows, the branches; <c>null</c> when they agree. Lean: <c>algorithmBodyDifference?</c>.
    /// </summary>
    internal static AlgorithmBodyField? BodyDifference(Algorithm first, Algorithm next, ValidationWork? work = null)
        => (first, next) switch
        {
            (Algorithm.User a, Algorithm.User b) => !SameParameterPatterns(a.ParameterPatterns, b.ParameterPatterns, work)
                ? AlgorithmBodyField.Parameters
                : !AliasDeclarationTargets.SameWrittenTargets(a.Output, b.Output, work, compareLiteralRepresentation: true)
                    ? AlgorithmBodyField.Output
                    : null,
            (Algorithm.Conditional a, Algorithm.Conditional b) => SameBranches(a.Branches, b.Branches, work)
                ? null
                : AlgorithmBodyField.Branches,
            (Algorithm.User or Algorithm.Conditional, Algorithm.User or Algorithm.Conditional) => AlgorithmBodyField.Kind,
            _ => null,
        };

    // Lean: `reprStr` of the two parameter pattern lists: the same shapes, capture names and kinds, in order.
    private static bool SameParameterPatterns(IReadOnlyList<ParameterPattern> left, IReadOnlyList<ParameterPattern> right,
        ValidationWork? work)
    {
        if (ReferenceEquals(left, right))
            return true;
        var pending = new Stack<(IReadOnlyList<ParameterPattern> Left, IReadOnlyList<ParameterPattern> Right)>();
        var visited = new HashSet<RecordGraphEquality.ReferencePair>();
        pending.Push((left, right));
        while (pending.TryPop(out var lists))
        {
            if (ReferenceEquals(lists.Left, lists.Right) || !visited.Add(new(lists.Left, lists.Right)))
                continue;
            if (lists.Left.Count != lists.Right.Count)
                return false;
            for (var index = 0; index < lists.Left.Count; index++)
            {
                work?.Step();
                var (a, b) = (lists.Left[index], lists.Right[index]);
                if (ReferenceEquals(a, b))
                    continue;
                var same = a switch
                {
                    CaptureParameterPattern capture => b is CaptureParameterPattern other
                        && string.Equals(capture.Name, other.Name, StringComparison.Ordinal) && capture.Kind == other.Kind,
                    SequenceValueParameterPattern sequence => b is SequenceValueParameterPattern other && Push(pending, sequence.Items, other.Items),
                    ListValueParameterPattern list => b is ListValueParameterPattern other && Push(pending, list.Items, other.Items),
                    UnpackingParameterPattern unpacking => b is UnpackingParameterPattern other && Push(pending, unpacking.Items, other.Items),
                };
                if (!same)
                    return false;
            }
        }
        return true;
    }

    // Lean: each branch's pattern by `reprStr`, and its body like a block written in a target (its declaration).
    private static bool SameBranches(IReadOnlyList<CondBranch> left, IReadOnlyList<CondBranch> right, ValidationWork? work)
    {
        if (ReferenceEquals(left, right))
            return true;
        if (left.Count != right.Count)
            return false;
        for (var index = 0; index < left.Count; index++)
        {
            work?.Step();
            var (a, b) = (left[index], right[index]);
            if (ReferenceEquals(a, b))
                continue;
            if (!AliasDeclarationTargets.SameBlock(a.Body, b.Body) || !SamePattern(a.Pattern, b.Pattern, work))
                return false;
        }
        return true;
    }

    // A clause pattern as the Lean encoder writes it: its shape, binder names and kinds, and literal values.
    private static bool SamePattern(Pattern left, Pattern right, ValidationWork? work)
    {
        var pending = new Stack<(Pattern Left, Pattern Right)>();
        var visited = new HashSet<RecordGraphEquality.ReferencePair>();
        pending.Push((left, right));
        while (pending.TryPop(out var pair))
        {
            work?.Step();
            var (a, b) = pair;
            if (ReferenceEquals(a, b) || !visited.Add(new(a, b)))
                continue;
            var same = a switch
            {
                Pattern.Bind bind => b is Pattern.Bind other
                    && string.Equals(bind.Name, other.Name, StringComparison.Ordinal) && bind.ParameterKind == other.ParameterKind,
                Pattern.LitInt number => b is Pattern.LitInt other && AliasDeclarationTargets.SameLiteralRepresentation(number.Value, other.Value),
                Pattern.LitString text => b is Pattern.LitString other && string.Equals(text.Value, other.Value, StringComparison.Ordinal),
                Pattern.LitBool flag => b is Pattern.LitBool other && flag.Value == other.Value,
                Pattern.SequenceValue sequence => b is Pattern.SequenceValue other && PushItems(pending, sequence.Items, other.Items, work),
                Pattern.ListValue list => b is Pattern.ListValue other && PushItems(pending, list.Items, other.Items, work),
            };
            if (!same)
                return false;
        }
        return true;
    }

    private static bool Push(Stack<(IReadOnlyList<ParameterPattern>, IReadOnlyList<ParameterPattern>)> pending,
        IReadOnlyList<ParameterPattern> left, IReadOnlyList<ParameterPattern> right)
    {
        pending.Push((left, right));
        return true;
    }

    private static bool PushItems(Stack<(Pattern, Pattern)> pending, IReadOnlyList<Pattern> left,
        IReadOnlyList<Pattern> right, ValidationWork? work)
    {
        if (left.Count != right.Count)
            return false;
        for (var index = 0; index < left.Count; index++)
        {
            work?.Step();
            pending.Push((left[index], right[index]));
        }
        return true;
    }

    private static void PushParent(Stack<object> pending, ScopeCtx? parent)
    {
        if (parent is not null)
            pending.Push(parent);
    }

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

/// <summary>
/// Confirms the source engine's compiler output against its lookup publication, which names the exact root as
/// the unit's entry (<see cref="CompletedStructurePublication.MatchesEntry"/>). The source engine owns this
/// tree from compilation to evaluation. Publication metadata alone does not establish that a tree received
/// from a caller still matches the compiler output. A failed publication is unusable.
/// </summary>
internal static class ElaboratedPrograms
{
    /// <summary>Whether <paramref name="program"/> is a block whose algorithm is a root the front end completed.</summary>
    internal static bool Holds(Expr program)
        => program is Expr.AlgorithmExpr { Algorithm: var root }
            && root.CompletedStructure is { Entry: not null } publication
            && !publication.Facts.IsFailed
            && publication.MatchesEntry(root);
}

/// <summary>
/// The admission walk's PROOF that a graph holds no algorithm body conflict
/// (<see cref="AstStructuralPreflight.AdmittedProgramFacts.AlgorithmBodiesAgree"/>): fed every node of a complete walk,
/// it remembers the first standalone algorithm of each declaration. A later algorithm of the same kind whose parameter
/// patterns and output rows (a family: its branches) are the same list objects already agrees with it; any other
/// requires the comparison of <see cref="AlgorithmDeclarationBodies"/> after structural admission.
/// </summary>
internal struct AlgorithmBodyGate
{
    private Algorithm? _first;
    private Dictionary<DeclarationIdentity, Algorithm>? _firstOfDeclaration;

    /// <summary>Whether one declaration was seen with two kinds or with distinct parameter, row or branch list objects.</summary>
    internal bool MayConflict { get; private set; }

    internal void Note(object node)
    {
        if (MayConflict || node is not Algorithm { DeferredRegion: null, Declaration: { } declaration } algorithm
            || algorithm is not (Algorithm.User or Algorithm.Conditional))
            return;
        if (_first is null)
        {
            _first = algorithm;
            return;
        }

        if (_firstOfDeclaration is null)
        {
            if (ReferenceEquals(_first.Declaration, declaration))
            {
                Compare(_first, algorithm);
                return;
            }

            _firstOfDeclaration = new() { [_first.Declaration!] = _first };
        }

        if (!_firstOfDeclaration.TryGetValue(declaration, out var earlier))
            _firstOfDeclaration.Add(declaration, algorithm);
        else
            Compare(earlier, algorithm);
    }

    private void Compare(Algorithm first, Algorithm next)
    {
        var same = (first, next) switch
        {
            (Algorithm.User a, Algorithm.User b) => ReferenceEquals(a.ParameterPatterns, b.ParameterPatterns)
                && ReferenceEquals(a.Output, b.Output),
            (Algorithm.Conditional a, Algorithm.Conditional b) => ReferenceEquals(a.Branches, b.Branches),
            _ => false,
        };
        if (!same)
            MayConflict = true;
    }
}

/// <summary>
/// The part of the written body in which two standalone algorithms of one declaration differ (owner decision of
/// 2026-12-08, option 4), in the order the rule compares them (<see cref="AlgorithmDeclarationBodies.BodyDifference"/>).
/// Lean: <c>AlgorithmBodyField</c>.
/// </summary>
internal enum AlgorithmBodyField
{
    /// <summary>The kind: an algorithm with output rows or a clause family.</summary>
    Kind,

    /// <summary>The parameter patterns, in order.</summary>
    Parameters,

    /// <summary>The output rows, in order, as written targets.</summary>
    Output,

    /// <summary>The clause family's branches, in order.</summary>
    Branches,
}
