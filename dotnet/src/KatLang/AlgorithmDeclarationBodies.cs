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
/// <para><b>Compiler output.</b> The rule holds for compiled programs too, with no exemption: every program the
/// evaluator receives is compared, the source engine's own compiler output included. The front end gives each
/// elaboration that changed the written body of its source (a context-specific elaboration of a shared body,
/// SHARED-GRAPH-1, among them) an identity of its own that keeps a link to the written declaration
/// (<see cref="FrontEndElaborations"/>, owner decision of 2026-12-09, option 2), so a compiled program holds one written
/// body per declaration identity like any program a host writes. Lean: <c>algorithmBodyViolation?</c>, the algorithm
/// body half of <c>declarationStructureViolation?</c>, applied by <c>checkProgramAdmission</c> after the declaration
/// identity rules and the internal step rule, which have no C# kind, and before the walk. Lean has no front end and
/// judges every program it receives; no program of its corpora holds two bodies of one declaration.</para>
/// </summary>
internal static class AlgorithmDeclarationBodies
{
    /// <summary>
    /// The first algorithm, in input traversal order, whose written body differs from the first algorithm of the same
    /// declaration (<see cref="PreEvaluationAstViolation.AlgorithmBodyConflict"/>; Lean: <c>algorithmBodyConflictIn?</c>
    /// over <c>structureOccurrencesExpr</c>), or null. The walk visits each node once: a node reached again holds only
    /// algorithms it already compared. Each algorithm is compared with the first one of its declaration as one whole
    /// (<see cref="BodyDifference"/>), so the scan's work is near-linear in the distinct nodes and edges of the graph,
    /// whatever its bodies share.
    /// </summary>
    internal static PreEvaluationAstViolation.AlgorithmBodyConflict? FindFirstConflict(
        Expr root, ValidationWork? work, int nodeCountHint = 0)
        => Scan(root, work, nodeCountHint, conflicting: null, levelNames: null, out _);

    /// <summary>
    /// <see cref="FindFirstConflict"/> for a caller that also owes THE DUPLICATE NAME
    /// RULE (<see cref="DuplicatePropertyNames"/>) and has no admission walk's answer to it. The levels that rule
    /// judges are exactly the algorithms and parent scopes this scan visits, so the scan asks each of them through
    /// <paramref name="levelNames"/>, the caller's per-list verdict table
    /// (<see cref="DuplicatePropertyNames.ListHoldsDuplicate"/>). When it returns no conflict it visited every
    /// level, and <paramref name="someLevelRepeatsName"/> is the complete answer: <c>false</c> proves the graph
    /// declares each name once, and <c>true</c> leaves the verdict to the ordered scan
    /// (<see cref="DuplicatePropertyNames.FindFirst"/>), which reads what this scan stored. A returned conflict
    /// precedes every duplicate, and the answer is then partial.
    /// </summary>
    internal static PreEvaluationAstViolation.AlgorithmBodyConflict? FindFirstConflictAskingLevels(
        Expr root, ValidationWork? work, int nodeCountHint, Evaluation.PropertyBindingIndexCache levelNames,
        out bool someLevelRepeatsName)
        => Scan(root, work, nodeCountHint, conflicting: null, levelNames, out someLevelRepeatsName);

    /// <summary>
    /// Every declaration of the graph under <paramref name="root"/> that the rule refuses: one held by an algorithm whose
    /// written body differs from the first algorithm of that declaration, in the order and by the comparison of
    /// <see cref="FindFirstConflict"/>; null when the graph holds the rule. The front end asks before it elaborates a
    /// graph that repeats a declaration (<see cref="StaticStructureOperation.ConflictingDeclarations"/>): such a
    /// declaration is the host's own change and keeps its one identity (<see cref="FrontEndElaborations"/>).
    /// </summary>
    internal static HashSet<DeclarationIdentity>? ConflictingDeclarations(Algorithm root, CancellationToken cancellationToken = default)
    {
        var conflicting = new HashSet<DeclarationIdentity>();
        Scan(new Expr.AlgorithmExpr(root), CancellableWork(cancellationToken), nodeCountHint: 0, conflicting, levelNames: null, out _);
        return conflicting.Count == 0 ? null : conflicting;
    }

    /// <summary>
    /// The countdown under which the front end's own uses of the rule observe <paramref name="cancellationToken"/>
    /// (<see cref="ConflictingDeclarations"/>, <see cref="FrontEndElaborations"/>): one check per block of comparison
    /// work, as admission's (<see cref="ValidationWork"/>), recorded as no evaluator checkpoint. Null when the token
    /// cannot be cancelled.
    /// </summary>
    internal static ValidationWork? CancellableWork(CancellationToken cancellationToken)
        => cancellationToken.CanBeCanceled ? new ValidationWork(observations: null, cancellationToken) : null;

    // THE ONE WALK of the rule. Without `conflicting` it returns the first conflict. With it, it records every conflicting
    // declaration instead and returns null. With `levelNames` it also asks every level it visits whether it repeats a name.
    private static PreEvaluationAstViolation.AlgorithmBodyConflict? Scan(
        Expr root, ValidationWork? work, int nodeCountHint, HashSet<DeclarationIdentity>? conflicting,
        Evaluation.PropertyBindingIndexCache? levelNames, out bool someLevelRepeatsName)
    {
        someLevelRepeatsName = false;
        var nameWork = new DuplicateScanWork(work?.CancellationToken ?? default);
        var visited = new HashSet<object>(nodeCountHint, ReferenceEqualityComparer.Instance);
        var first = new Dictionary<DeclarationIdentity, Algorithm>();
        WrittenAgreement? agreement = null;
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
                    if (levelNames is not null && DuplicatePropertyNames.ListHoldsDuplicate(scope.Properties, levelNames, ref nameWork))
                        someLevelRepeatsName = true;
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
                    if (levelNames is not null && DuplicatePropertyNames.ListHoldsDuplicate(algorithm.Properties, levelNames, ref nameWork))
                        someLevelRepeatsName = true;
                    if (algorithm is Algorithm.User or Algorithm.Conditional && algorithm.Declaration is { } declaration)
                    {
                        if (!first.TryGetValue(declaration, out var earlier))
                            first.Add(declaration, algorithm);
                        else if (!ReferenceEquals(earlier, algorithm) && conflicting?.Contains(declaration) != true
                            && CompareBodies(earlier, algorithm, work, agreement ??= new()) is { } field)
                        {
                            if (conflicting is null)
                                return new(field, earlier is Algorithm.Conditional);
                            conflicting.Add(declaration);
                            // A failed comparison may have joined unequal nodes before checking their children.
                            // Start a fresh agreement before collecting conflicts in the remaining declarations.
                            agreement = null;
                        }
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
    /// <para>The two bodies are compared as ONE WHOLE, under one <see cref="WrittenAgreement"/>: a row, a pattern or a
    /// subexpression that several rows or branches share is compared once for the whole body, never once per row, so
    /// the work is near-linear in the distinct nodes and edges of the two bodies however they share (the SHARED-DAG
    /// guarantee). Admission and the front end ask the same comparison; <paramref name="work"/> is the asker's
    /// cancellation countdown.</para>
    /// </summary>
    internal static AlgorithmBodyField? BodyDifference(Algorithm first, Algorithm next, ValidationWork? work = null)
        => CompareBodies(first, next, work, new WrittenAgreement());

    // The scan retains successful unions across views, so an equal row shared by many bodies is compared once.
    private static AlgorithmBodyField? CompareBodies(Algorithm first, Algorithm next, ValidationWork? work, WrittenAgreement agreement)
        => (first, next) switch
        {
            (Algorithm.User a, Algorithm.User b) => !SameParameterPatterns(a.ParameterPatterns, b.ParameterPatterns, work, agreement)
                ? AlgorithmBodyField.Parameters
                : !AliasDeclarationTargets.SameWrittenTargets(a.Output, b.Output, work, agreement)
                    ? AlgorithmBodyField.Output
                    : null,
            (Algorithm.Conditional a, Algorithm.Conditional b) => SameBranches(a.Branches, b.Branches, work, agreement)
                ? null
                : AlgorithmBodyField.Branches,
            (Algorithm.User or Algorithm.Conditional, Algorithm.User or Algorithm.Conditional) => AlgorithmBodyField.Kind,
            _ => null,
        };

    /// <summary>
    /// Whether two standalone algorithms hold ONE WRITTEN BODY: <see cref="BodyDifference"/> finds no difference.
    /// </summary>
    internal static bool SameWrittenBody(Algorithm first, Algorithm next, ValidationWork? work = null)
        => ReferenceEquals(first, next) || BodyDifference(first, next, work) is null;

    // Lean: `reprStr` of the two parameter pattern lists: the same shapes, capture names and kinds, in order.
    private static bool SameParameterPatterns(IReadOnlyList<ParameterPattern> left, IReadOnlyList<ParameterPattern> right,
        ValidationWork? work, WrittenAgreement agreement)
    {
        if (ReferenceEquals(left, right))
            return true;
        var pending = new Stack<(IReadOnlyList<ParameterPattern> Left, IReadOnlyList<ParameterPattern> Right)>();
        pending.Push((left, right));
        while (pending.TryPop(out var lists))
        {
            if (ReferenceEquals(lists.Left, lists.Right) || !agreement.Assume(lists.Left, lists.Right))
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
    private static bool SameBranches(IReadOnlyList<CondBranch> left, IReadOnlyList<CondBranch> right, ValidationWork? work,
        WrittenAgreement agreement)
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
            if (!AliasDeclarationTargets.SameBlock(a.Body, b.Body) || !SamePattern(a.Pattern, b.Pattern, work, agreement))
                return false;
        }
        return true;
    }

    // A clause pattern as the Lean encoder writes it: its shape, binder names and kinds, and literal values.
    private static bool SamePattern(Pattern left, Pattern right, ValidationWork? work, WrittenAgreement agreement)
    {
        var pending = new Stack<(Pattern Left, Pattern Right)>();
        pending.Push((left, right));
        while (pending.TryPop(out var pair))
        {
            work?.Step();
            var (a, b) = pair;
            if (ReferenceEquals(a, b) || !agreement.Assume(a, b))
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
/// <b>ONE DECLARATION, ONE WRITTEN BODY IN COMPILED PROGRAMS</b> (owner decision of 2026-12-09, option 2). A front-end
/// pass rewrites bodies, and what it publishes can hold one declaration more than once: it elaborates a written body
/// that several binding regions reach (SHARED-GRAPH-1) once per region, and two regions can elaborate it differently
/// (<c>S = F + 0</c>, held by a level whose <c>F</c> takes one argument and by a level whose <c>F</c> takes two, becomes
/// <c>S(x)</c> in one and <c>S(y, z)</c> in the other); and the program keeps, as written, whatever the pass does not
/// elaborate, such as the declarations of a host-supplied parent scope, beside its elaboration of the same algorithm.
/// So an identity names one written body in what a pass publishes, by ONE RULE applied to every elaboration, the
/// root's included, before the pass publishes, memoizes or embeds it:
/// <list type="bullet">
/// <item>An elaboration whose written body (<see cref="AlgorithmDeclarationBodies.SameWrittenBody"/>) is its SOURCE's
/// (what the pass elaborated) keeps its source's identity.</item>
/// <item>An elaboration that changed its source's written body receives an ELABORATION IDENTITY of the same written
/// declaration (<see cref="DeclarationIdentity.NewElaboration"/>, <see cref="Algorithm.WithElaborationIdentity"/>):
/// the identity of the pass's first changed elaboration of that declaration when their bodies agree, otherwise a
/// fresh one.</item>
/// </list>
/// The input's algorithms of one identity hold one body, so every algorithm the pass publishes under an identity of
/// the input (kept as written, or elaborated unchanged) holds that body, and every algorithm under an identity the pass
/// gave agrees with the first one that received it: the compiled program holds the algorithm body rule whenever the
/// program the pass received does, whichever occurrences the pass elaborated, and the evaluator judges it with no
/// exemption. A pass produces a body after the bodies written in it, so a block written in its rows already carries its
/// own identity when the body is compared: a body that holds a block the pass gave another identity is a changed body.
/// <para><b>The host's own change.</b> A declaration the program the front end received ALREADY holds with two written
/// bodies (<see cref="StaticStructureOperation.ConflictingDeclarations"/>: a <c>with</c> copy that changed its body) is
/// not elaborated into this: the passes give its elaborations no identity, so the compiled program is judged as the
/// host wrote it and admission refuses it as it refuses that input.</para>
/// <para><b>The written link.</b> The link to the written declaration (<see cref="DeclarationIdentity.Written"/>) is what
/// the front end's static structure keys read (<see cref="OpenProviderIdentity.DeclarationOf"/>, a scope's
/// <see cref="ElaboratedPropertyScope.OwnerDeclaration"/>), so every elaboration of one written body is one static
/// declaration, and spans, diagnostics and provenance, which the copy keeps, point at the one written declaration however
/// many identities its elaborations hold. Evaluation and admission read the identity itself.</para>
/// <para><b>Work.</b> An elaboration is compared with its source and with at most one earlier elaboration, each as one
/// whole (<see cref="AlgorithmDeclarationBodies.BodyDifference"/>), so the work is near-linear in what the pass
/// produces, and it observes the operation's cancellation; two later elaborations that agree with each other but not
/// with the first changed one therefore hold distinct identities, which the rule allows. A pass keeps this table only
/// when its output can hold one declaration twice (<see cref="StaticStructureOperation.MayHoldOneDeclarationTwice"/>): a
/// parsed program holds each declaration once and elaborates it once, so its passes give no identity and compare
/// nothing.</para>
/// </summary>
internal sealed class FrontEndElaborations(IReadOnlySet<DeclarationIdentity>? conflicting, CancellationToken cancellationToken = default)
{
    // Per declaration the pass elaborated: its first elaboration that changed the written body, under the identity it received.
    private readonly Dictionary<DeclarationIdentity, Algorithm> _changed = [];
    private readonly ValidationWork? _work = AlgorithmDeclarationBodies.CancellableWork(cancellationToken);

    /// <summary>
    /// <paramref name="elaboration"/>, the pass's elaboration of <paramref name="source"/>, under its declaration identity:
    /// unchanged when it holds its source's written body, or when the input already holds its declaration with two
    /// bodies; otherwise a copy under the identity of the pass's first changed elaboration of that declaration when
    /// their bodies agree, or under a fresh elaboration identity of the same written declaration. An alias, a builtin and
    /// a deferred placeholder are returned unchanged: the body rule holds none of them.
    /// </summary>
    internal T Identify<T>(Algorithm source, T elaboration) where T : Algorithm
    {
        if (elaboration is not (Algorithm.User or Algorithm.Conditional) || elaboration.DeferredRegion is not null
            || elaboration.Declaration is not { } declaration || !ReferenceEquals(declaration, source.Declaration))
            return elaboration;
        // The host's own change of a written body keeps its identity: admission refuses it, as it refuses the input.
        if (conflicting?.Contains(declaration) == true || AlgorithmDeclarationBodies.SameWrittenBody(source, elaboration, _work))
            return elaboration;
        if (_changed.TryGetValue(declaration, out var first))
        {
            return (T)elaboration.WithElaborationIdentity(AlgorithmDeclarationBodies.SameWrittenBody(first, elaboration, _work)
                ? first.Declaration!
                : declaration.NewElaboration());
        }

        var identified = (T)elaboration.WithElaborationIdentity(declaration.NewElaboration());
        _changed.Add(declaration, identified);
        return identified;
    }
}

/// <summary>
/// What comparisons of written bodies have taken to agree so far
/// (<see cref="AlgorithmDeclarationBodies.BodyDifference"/>): a union-find over the compared nodes (expressions,
/// patterns and pattern lists, by reference). A pair is compared only when the two nodes are not yet in one class, and
/// is then merged before its parts are compared, so a comparison merges at most once per distinct node and reads each
/// merged node's parts once: near-linear in the nodes and edges of the two bodies, whatever they share and however
/// differently the two sides share it (a set of visited PAIRS, which the comparison of one alias target keeps, can
/// meet one node paired with many). The answer is the pairwise comparison's: every merged pair has had its own fields
/// compared and its parts queued, so a comparison that finishes has shown the two unfoldings equal, and one that meets
/// a difference stops at once. Successful comparisons can share the agreement during one scan of an immutable graph.
/// After a difference the classes are unproven and the scan discards the agreement.
/// </summary>
internal sealed class WrittenAgreement
{
    private Dictionary<object, object>? _parent;

    /// <summary>
    /// Whether <paramref name="left"/> and <paramref name="right"/> must still be compared: false when they are already
    /// taken to agree, otherwise they are merged and the caller compares their own fields and queues their parts.
    /// </summary>
    internal bool Assume(object left, object right)
    {
        _parent ??= new(ReferenceEqualityComparer.Instance);
        var (a, b) = (Find(left), Find(right));
        if (ReferenceEquals(a, b))
            return false;
        _parent[a] = b;
        return true;
    }

    private object Find(object node)
    {
        var root = node;
        while (_parent!.TryGetValue(root, out var next))
            root = next;
        // Path compression: every node on the way now names its class directly.
        while (!ReferenceEquals(node, root))
        {
            var next = _parent[node];
            _parent[node] = root;
            node = next;
        }
        return root;
    }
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
