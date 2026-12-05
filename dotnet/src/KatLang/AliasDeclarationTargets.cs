namespace KatLang;

/// <summary>
/// <b>THE ALIAS DECLARATION RULE</b> (FWD-03, owner decision of 2026-12-04, option B) of a host-built
/// tree: within one DECLARING LEVEL, one alias declaration identity (<see cref="Algorithm.Declaration"/>)
/// names ONE written target. A host may reuse an alias declaration — one object reached twice, or a
/// record copy (<c>with</c>), which keeps the declaration — but every identity the evaluator builds for
/// an alias binding reads that declaration together with the scope the alias is wired under: the
/// chase visit (<c>AliasChaseVisit</c>), the static-end memo (<c>AliasTargetKey</c>), the route
/// decision and the alias's own property (<c>AliasOwnProperty</c>). A level holding two aliases of one
/// declaration with different written targets would let one binding stand for the other, so it is
/// refused before evaluation (<see cref="PreEvaluationAstViolation.AliasDeclarationConflict"/>), and the
/// host author corrects it by constructing the changed copy as a new alias (a fresh declaration).
/// <para>Callable identity includes the declaring chain, its component views, host provenance and
/// activations. Open heads keep their host parent or bind at the prelude. Modules use their chain
/// root. A deferred placeholder contributes its complete host parent. Lean: <c>aliasDeclarationViolation?</c>.</para>
/// </summary>
internal static class AliasDeclarationTargets
{
    /// <summary>
    /// The first occurrence whose written target differs from the earlier target of the same
    /// binding, in input traversal order. Lean: <c>aliasDeclarationConflictExpr?</c>.
    /// </summary>
    internal static PreEvaluationAstViolation.AliasDeclarationConflict? FindFirstConflict(
        Expr root, ValidationWork? work, int nodeCountHint = 0)
        => new Scan(work, nodeCountHint).Run(root);

    /// <summary>
    /// Whether two alias targets are ONE WRITTEN TARGET: the same expression structure, compared
    /// field by field as the Lean encoder reads it (source positions and front-end metadata take no
    /// part), where an algorithm written in a target is the same block exactly when it is the same
    /// declaration (a builtin: the same builtin). An equivalence relation. Lean: <c>aliasTargetsAgree</c>.
    /// </summary>
    internal static bool SameWrittenTarget(Expr left, Expr right, ValidationWork? work = null)
    {
        if (ReferenceEquals(left, right))
            return true;

        var pending = new Stack<(Expr Left, Expr Right)>();
        var visited = new HashSet<RecordGraphEquality.ReferencePair>();
        pending.Push((left, right));
        while (pending.TryPop(out var pair))
        {
            var (a, b) = pair;
            work?.Step();
            if (ReferenceEquals(a, b) || !visited.Add(new(a, b)))
                continue;

            var same = a switch
            {
                Expr.Num num => b is Expr.Num other && num.Value.Equals(other.Value),
                Expr.StringLiteral text => b is Expr.StringLiteral other && string.Equals(text.Value, other.Value, StringComparison.Ordinal),
                Expr.BoolLiteral flag => b is Expr.BoolLiteral other && flag.Value == other.Value,
                Expr.EmptySequence empty => b is Expr.EmptySequence other && empty.Depth == other.Depth,
                Expr.Resolve name => b is Expr.Resolve other && string.Equals(name.Name, other.Name, StringComparison.Ordinal),
                Expr.Param name => b is Expr.Param other && string.Equals(name.Name, other.Name, StringComparison.Ordinal),
                Expr.AlgorithmExpr block => b is Expr.AlgorithmExpr other && SameBlock(block.Algorithm, other.Algorithm),
                Expr.Capture capture => b is Expr.Capture other && PushAll(work, pending, capture.Body, other.Body),
                Expr.ListLiteral list => b is Expr.ListLiteral other && PushAll(work, pending, list.Items, other.Items),
                Expr.SequenceSpread spread => b is Expr.SequenceSpread other && Push(pending, spread.Operand, other.Operand),
                Expr.Unary unary => b is Expr.Unary other && unary.Op == other.Op && Push(pending, unary.Operand, other.Operand),
                Expr.Binary binary => b is Expr.Binary other && binary.Op == other.Op
                    && Push(pending, binary.Left, other.Left) && Push(pending, binary.Right, other.Right),
                Expr.Comparison comparison => b is Expr.Comparison other && SameLinks(work, pending, comparison, other),
                Expr.Index index => b is Expr.Index other
                    && Push(pending, index.Target, other.Target) && PushAll(work, pending, index.Selectors, other.Selectors),
                Expr.SequenceConstruct join => b is Expr.SequenceConstruct other
                    && Push(pending, join.Left, other.Left) && Push(pending, join.Right, other.Right),
                Expr.DotCall dot => b is Expr.DotCall other && SameDotCall(work, pending, dot, other),
                Expr.Call call => b is Expr.Call other
                    && Push(pending, call.Function, other.Function) && PushAll(work, pending, call.Args, other.Args),
                // C#-only nodes (the encoder refuses both): compared by their own fields.
                Expr.Grace grace => b is Expr.Grace other && grace.Weight == other.Weight && Push(pending, grace.Inner, other.Inner),
                Expr.NativeCall native => b is Expr.NativeCall other
                    && string.Equals(native.FnName, other.FnName, StringComparison.Ordinal)
                    && SameNames(native.ArgNames, other.ArgNames, work),
            };
            if (!same)
                return false;
        }

        return true;
    }

    // A block in a target is its declaration (Lean: `Expr.writtenTargetView`); a builtin has none and is its builtin.
    private static bool SameBlock(Algorithm left, Algorithm right)
        => left is Algorithm.Builtin builtin
            ? right is Algorithm.Builtin other && builtin.Id == other.Id
            : right is not Algorithm.Builtin && left.Declaration is { } declaration && ReferenceEquals(declaration, right.Declaration);

    private static bool SameNames(IReadOnlyList<string> left, IReadOnlyList<string> right, ValidationWork? work)
    {
        if (left.Count != right.Count)
            return false;
        for (var index = 0; index < left.Count; index++)
        {
            work?.Step();
            if (!string.Equals(left[index], right[index], StringComparison.Ordinal))
                return false;
        }
        return true;
    }

    private static bool SameLinks(ValidationWork? work, Stack<(Expr, Expr)> pending, Expr.Comparison left, Expr.Comparison right)
    {
        if (left.Links.Count != right.Links.Count)
            return false;
        for (var index = 0; index < left.Links.Count; index++)
        {
            work?.Step();
            if (left.Links[index].Op != right.Links[index].Op)
                return false;
        }

        Push(pending, left.First, right.First);
        for (var index = 0; index < left.Links.Count; index++)
        {
            work?.Step();
            Push(pending, left.Links[index].Operand, right.Links[index].Operand);
        }
        return true;
    }

    // The encoder's dot edge: target, member name, EFFECTIVE lexical fallback and the optional argument bundle.
    private static bool SameDotCall(ValidationWork? work, Stack<(Expr, Expr)> pending, Expr.DotCall left, Expr.DotCall right)
    {
        if (!string.Equals(left.Name, right.Name, StringComparison.Ordinal) || (left.Args is null) != (right.Args is null))
            return false;
        if (left.Args is { } leftArgs && !PushAll(work, pending, leftArgs, right.Args!))
            return false;
        Push(pending, left.Target, right.Target);
        Push(pending, left.EffectiveLexicalFallback, right.EffectiveLexicalFallback);
        return true;
    }

    private static bool Push(Stack<(Expr, Expr)> pending, Expr left, Expr right)
    {
        pending.Push((left, right));
        return true;
    }

    private static bool PushAll(ValidationWork? work, Stack<(Expr, Expr)> pending, IReadOnlyList<Expr> left, IReadOnlyList<Expr> right)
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

    /// <summary>Visit each input occurrence under its declaring scope, in written order. Reuse
    /// evaluator wiring for module roots and open heads. A host-supplied parent is also checked
    /// as input in its own right. Only the original input graph supplies children.</summary>
    private sealed class Scan(ValidationWork? work, int nodeCountHint)
    {
        private readonly record struct Visit(object Node, ScopeCtx Parent, bool OpenHead = false);

        private readonly Stack<Visit> _pending = new();
        private readonly HashSet<RecordGraphEquality.ReferencePair> _visited = [];
        private readonly HashSet<RecordGraphEquality.ReferencePair> _visitedOpen = [];
        private readonly HashSet<DeclarationIdentity> _multipleOwnerViews = [];
        private readonly HashSet<RecordGraphEquality.ReferencePair> _expandedUniqueOwners = [];
        private readonly Dictionary<object, int> _aliasReach = new(ReferenceEqualityComparer.Instance);
        private readonly Dictionary<DeclarationIdentity, List<Algorithm.Alias>> _aliases = [];
        private readonly ScopeCtx _global = Evaluator.AsScopeCtx(Evaluator.PreludeAlg);

        internal PreEvaluationAstViolation.AliasDeclarationConflict? Run(Expr root)
        {
            // Only a declaration presented with more than one target can need a context
            // comparison. Shared subgraphs reaching only other declarations are context-free.
            var candidates = CandidateDeclarations(root);
            if (candidates.Count == 0)
                return null;
            _pending.Push(new(root, _global));
            while (_pending.TryPop(out var visit))
            {
                work?.Step();
                var (node, parent, openHead) = visit;
                if (!AstStructuralPreflight.ReachesAlias(node, _aliasReach, work, candidates))
                    continue;

                var visits = openHead ? _visitedOpen : _visited;
                if (!visits.Add(new(node, parent)))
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
                            _pending.Push(new(child, parent, openHead && count == 0
                                && expr is Expr.AlgorithmExpr or Expr.DotCall { Args: null }));
                        }
                        break;
                    case OutputBundle bundle:
                        PushExpressions(bundle, parent);
                        break;
                    case ScopeCtx host:
                        PushParent(host.Parent);
                        PushProperties(host.Properties, host);
                        PushExpressions(host.Opens, host, openHead: true);
                        break;
                    case Algorithm algorithm:
                        // A deferred placeholder contributes its complete host parent only.
                        PushParent(algorithm.Parent);
                        if (algorithm.DeferredRegion is not null)
                            break;

                        var wired = openHead
                            ? Evaluator.WireOpenBlockToGlobalScope(algorithm, Evaluator.PreludeAlg)
                            : Evaluator.WithParent(algorithm, parent);
                        if (wired is Algorithm.Alias candidate && candidate.Declaration is { } id
                            && candidates.Contains(id) && Hold(candidate) is { } conflict)
                            return conflict;

                        // Only this input object can contribute this owning declaration to a chain.
                        // Every non-rooted descendant is therefore comparable only with another
                        // descendant of this same body. All are present at its first occurrence.
                        // A module below it can escape to the chain root, so keep each root distinct.
                        if (wired.Declaration is { } owner && !_multipleOwnerViews.Contains(owner)
                            && !_expandedUniqueOwners.Add(new(algorithm, Evaluator.ChainRoot(wired.Parent) ?? _global)))
                            break;

                        var scope = Evaluator.AsScopeCtx(wired);
                        switch (wired)
                        {
                            case Algorithm.User user:
                                PushExpressions(user.Output, scope);
                                break;
                            case Algorithm.Alias alias:
                                _pending.Push(new(alias.Target, scope));
                                break;
                            case Algorithm.Conditional family:
                                for (var index = family.Branches.Count - 1; index >= 0; index--)
                                {
                                    work?.Step();
                                    var branch = family.Branches[index];
                                    var names = branch.Pattern.BoundNamesExpandingSharedNodesOnce().Distinct(StringComparer.Ordinal).ToArray();
                                    _pending.Push(new(branch.Body, scope with { Parameters = names }));
                                }
                                break;
                        }
                        PushProperties(algorithm.Properties, scope);
                        PushExpressions(algorithm.Opens, scope, openHead: true);
                        break;
                }
            }
            return null;
        }

        private HashSet<DeclarationIdentity> CandidateDeclarations(Expr root)
        {
            var candidates = new HashSet<DeclarationIdentity>();
            var gate = new AliasDeclarationGate();
            var owners = new HashSet<DeclarationIdentity>();
            var visited = new HashSet<object>(nodeCountHint, ReferenceEqualityComparer.Instance);
            var pending = new Stack<object>();
            pending.Push(root);
            while (pending.TryPop(out var node))
            {
                work?.Step();
                if (!visited.Add(node))
                    continue;
                if (node is Algorithm { Declaration: { } owner } && !owners.Add(owner))
                    _multipleOwnerViews.Add(owner);
                if (node is ScopeCtx { Declaration: { } supplied })
                    _multipleOwnerViews.Add(supplied);
                gate.Note(node, candidates, work);
                for (var index = 0; AstStructuralPreflight.TryGetAliasValidationChild(node, index, out var child); index++)
                {
                    work?.Step();
                    pending.Push(child);
                }
            }
            return candidates;
        }

        private void PushParent(ScopeCtx? parent)
        {
            if (parent is not null)
                _pending.Push(new(parent, _global));
        }

        private void PushExpressions(IReadOnlyList<Expr> expressions, ScopeCtx parent, bool openHead = false)
        {
            for (var index = expressions.Count - 1; index >= 0; index--)
            {
                work?.Step();
                _pending.Push(new(expressions[index], parent, openHead));
            }
        }

        private void PushProperties(IReadOnlyList<Property> properties, ScopeCtx parent)
        {
            for (var index = properties.Count - 1; index >= 0; index--)
            {
                work?.Step();
                _pending.Push(new(properties[index].Value, parent));
            }
        }

        private PreEvaluationAstViolation.AliasDeclarationConflict? Hold(Algorithm.Alias alias)
        {
            if (alias.Declaration is not { } declaration)
                return null;
            if (!_aliases.TryGetValue(declaration, out var bindings))
                _aliases.Add(declaration, bindings = []);

            foreach (var first in bindings)
            {
                work?.Step();
                if (Evaluator.SameRepeatedCallableIdentity(first, alias))
                    return SameWrittenTarget(first.Target, alias.Target, work) ? null : new(first.Target, alias.Target);
            }
            bindings.Add(alias);
            return null;
        }
    }
}

/// <summary>
/// The admission walk's PROOF that a graph holds no alias declaration conflict
/// (<see cref="AstStructuralPreflight.AdmittedProgramFacts.AliasDeclarationsAgree"/>): fed every node of a
/// complete walk, it remembers the first target object of each declaration. Distinct objects
/// require a comparison after structural admission. Identical target objects already agree.
/// </summary>
internal struct AliasDeclarationGate
{
    private Algorithm.Alias? _first;
    private Dictionary<DeclarationIdentity, Algorithm.Alias>? _firstOfDeclaration;

    /// <summary>Whether one declaration was seen with distinct target objects.</summary>
    internal bool MayConflict { get; private set; }

    internal void Note(object node, HashSet<DeclarationIdentity>? candidates = null, ValidationWork? work = null)
    {
        if ((MayConflict && candidates is null) || node is not Algorithm.Alias { DeferredRegion: null, Declaration: { } declaration } alias)
            return;
        if (_first is null)
        {
            _first = alias;
            return;
        }

        if (_firstOfDeclaration is null)
        {
            if (ReferenceEquals(_first.Declaration, declaration))
            {
                Compare(_first, alias, declaration, candidates, work);
                return;
            }

            _firstOfDeclaration = new() { [_first.Declaration!] = _first };
        }

        if (!_firstOfDeclaration.TryGetValue(declaration, out var earlier))
            _firstOfDeclaration.Add(declaration, alias);
        else
            Compare(earlier, alias, declaration, candidates, work);
    }

    private void Compare(Algorithm.Alias first, Algorithm.Alias next, DeclarationIdentity declaration,
        HashSet<DeclarationIdentity>? candidates, ValidationWork? work)
    {
        if (ReferenceEquals(first.Target, next.Target))
            return;
        // The preflight tests references only. Compare target structure only on the already
        // admitted graph, where this second pass can rule out a merely rebuilt target.
        if (candidates is null)
            MayConflict = true;
        else if (!candidates.Contains(declaration) && !AliasDeclarationTargets.SameWrittenTarget(first.Target, next.Target, work))
        {
            MayConflict = true;
            candidates.Add(declaration);
        }
    }
}
