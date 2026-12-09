using System.Numerics;
using System.Runtime.CompilerServices;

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
/// <para><b>The declaration fields</b> (owner decision of 2026-12-07, option 2). The same reading makes an alias's
/// other RESOLVING fields part of its declaration: its kind (<see cref="Algorithm.Alias.IsReference"/>) decides
/// whether <c>A.X</c> reads <c>X</c> among the target's members or among the alias's own, and its own <c>open</c>
/// targets and declarations take part in resolving the target and, for a carrier, are its members. Two aliases of
/// one binding with one written target must also agree on these fields (<see cref="FieldDifference"/>); the first
/// that does not is refused (<see cref="PreEvaluationAstViolation.AliasDeclarationFieldConflict"/>) after every
/// written-target conflict, which the same scan reports first, and before the validation walk. The comparison is
/// structural and evaluates nothing: a kind is its flag, <c>open</c> targets compare in order as written targets
/// (<see cref="SameWrittenTarget"/>), and declarations compare in order by name, visibility, exposure, owner
/// metadata and the declared algorithm's declaration (<see cref="SameMember"/>), never by a property's own
/// sharing identity or its source spans. Lean: <c>aliasDeclarationFieldViolation?</c>, applied by
/// <c>checkProgramAdmission</c> right after the host provenance check.</para>
/// <para><b>List storage</b> (owner decision of 2026-12-09, option A). The field comparison reads a list's WRITTEN
/// CONTENTS, never its storage: a host may rebuild an equivalent ordered open or declaration list while copying an
/// alias, and allocating a list is no conflict (the reference test of <see cref="AliasDeclarationGate"/> only lets an
/// unchanged list skip the comparison). Rebuilding a nonempty list creates another view
/// (<c>Evaluator.IsSameDeclaringLevel</c> compares nonempty lists by reference; Lean <c>sameDeclaringScope</c> uses the
/// encoder's view tokens). Opening both views can be ambiguous if they reach providers in distinct declaring scopes
/// (HP-38c/d, HP-38i/j). Both views in HP-38h reach the same provider. The rule adds no property-slot identity requirement and merges no
/// providers; a changed written body under one declaration is the algorithm body rule's
/// (<see cref="AlgorithmDeclarationBodies"/>, HP-38k).</para>
/// <para><b>Numeric literals</b> (owner decision of 2026-12-08, option 2). A number written in a target or in an own
/// <c>open</c> target, at any depth of its expression outside a written block (a block is its declaration), is compared
/// by its stored Decimal128 representation, all 128 bits
/// (<see cref="SameLiteralRepresentation"/>): <c>1</c> and <c>1.0</c>, <c>1000</c> and <c>1e3</c>, <c>0</c> and
/// <c>-0</c>, and NaNs of different sign or payload are different written targets, and two identical representations,
/// identical NaNs included, are one, whatever source spelling or rendered text produced them. The rule decides
/// admission only: the numeric equality <c>==</c> evaluates is unchanged (<c>1 == 1.0</c> is <c>true</c>), and a target
/// that passes it is still held to the later checks, such as the static-path check of the validation walk. Lean's
/// literal is an <c>Int</c> with one representation per value, so the Lean encoder refuses a number in these positions
/// whose representation is not the one its digits parse to; the other representations are C#-only coverage.</para>
/// </summary>
internal static class AliasDeclarationTargets
{
    /// <summary>
    /// The first occurrence whose written target differs from the earlier target of the same
    /// binding, in input traversal order (<see cref="PreEvaluationAstViolation.AliasDeclarationConflict"/>;
    /// Lean: <c>aliasDeclarationConflictExpr?</c>); failing that, the first occurrence whose declaration
    /// fields differ from the earlier occurrence of the same binding, in the same order
    /// (<see cref="PreEvaluationAstViolation.AliasDeclarationFieldConflict"/>; Lean:
    /// <c>aliasDeclarationFieldConflictExpr?</c>).
    /// </summary>
    internal static PreEvaluationAstViolation? FindFirstConflict(
        Expr root, ValidationWork? work, int nodeCountHint = 0)
        => new Scan(work, nodeCountHint).Run(root);

    /// <summary>
    /// Whether two alias targets are ONE WRITTEN TARGET: the same expression structure, compared
    /// field by field as the Lean encoder reads it (source positions and front-end metadata take no
    /// part), where an algorithm written in a target is the same block exactly when it is the same
    /// declaration (a builtin: the same builtin), and a numeric literal anywhere in the structure is
    /// the same literal exactly when it stores the same representation
    /// (<see cref="SameLiteralRepresentation"/>). Lean: <c>aliasTargetsAgree</c>, whose <c>Int</c>
    /// literal has one representation per value; the encoder prints a number in these positions
    /// only in the representation that its own digits parse to.
    /// <para>The alias declaration rule compares one pair of targets per call, each pair of nodes once.
    /// The algorithm body rule compares whole bodies (<see cref="AlgorithmDeclarationBodies.BodyDifference"/>) and passes
    /// one <paramref name="agreement"/> for the whole comparison instead: what one row already took to agree is never
    /// compared again by a later row. <paramref name="work"/> is the asker's cancellation countdown.</para>
    /// </summary>
    internal static bool SameWrittenTarget(Expr left, Expr right, ValidationWork? work = null, WrittenAgreement? agreement = null)
    {
        if (ReferenceEquals(left, right))
            return true;

        var pending = new Stack<(Expr Left, Expr Right)>();
        var visited = agreement is null ? new HashSet<RecordGraphEquality.ReferencePair>() : null;
        pending.Push((left, right));
        while (pending.TryPop(out var pair))
        {
            var (a, b) = pair;
            work?.Step();
            if (ReferenceEquals(a, b) || !(agreement?.Assume(a, b) ?? visited!.Add(new(a, b))))
                continue;

            var same = a switch
            {
                Expr.Num num => b is Expr.Num other && SameLiteralRepresentation(num.Value, other.Value),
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

    /// <summary>
    /// Whether two WRITTEN numeric literals are one literal: the same stored Decimal128 representation, all 128 bits
    /// (FWD-03 and the algorithm body rule, owner decision of 2026-12-08, option 2). The representation carries what a
    /// numeric value does not: the quantum (<c>1</c> and <c>1.0</c>, <c>1000</c> and <c>1e3</c>), the sign of a zero
    /// (<c>0</c> and <c>-0</c>) and a NaN's sign and payload. So two literals of one value can differ, and two identical
    /// NaNs are one literal. This compares written data and evaluates nothing; the numeric equality <c>==</c> evaluates
    /// is Decimal128 value equality and is not this comparison (<c>1 == 1.0</c> is <c>true</c>).
    /// </summary>
    internal static bool SameLiteralRepresentation(Decimal128 left, Decimal128 right)
        => Unsafe.BitCast<Decimal128, UInt128>(left) == Unsafe.BitCast<Decimal128, UInt128>(right);

    // A block in a target is its declaration (Lean: `Expr.writtenTargetView`); a builtin has none and is its builtin.
    internal static bool SameBlock(Algorithm left, Algorithm right)
        => left is Algorithm.Builtin builtin
            ? right is Algorithm.Builtin other && builtin.Id == other.Id
            : right is not Algorithm.Builtin && left.Declaration is { } declaration && ReferenceEquals(declaration, right.Declaration);

    /// <summary>
    /// The first declaration field in which <paramref name="next"/> differs from <paramref name="first"/>, two aliases
    /// of one binding with one written target, in the rule's order: the kind, the own <c>open</c> targets, the own
    /// declarations; <c>null</c> when they agree. Lean: <c>aliasFieldDifference?</c>.
    /// </summary>
    internal static AliasDeclarationField? FieldDifference(Algorithm.Alias first, Algorithm.Alias next, ValidationWork? work = null)
    {
        if (first.IsReference != next.IsReference)
            return AliasDeclarationField.Kind;
        if (!SameWrittenTargets(first.Opens, next.Opens, work))
            return AliasDeclarationField.Opens;
        if (!SameDeclarations(first.Properties, next.Properties, work))
            return AliasDeclarationField.Declarations;
        return null;
    }

    // Lean: `aliasExprListsAgree`, position by position.
    internal static bool SameWrittenTargets(IReadOnlyList<Expr> left, IReadOnlyList<Expr> right, ValidationWork? work,
        WrittenAgreement? agreement = null)
    {
        if (ReferenceEquals(left, right))
            return true;
        if (left.Count != right.Count)
            return false;
        for (var index = 0; index < left.Count; index++)
        {
            work?.Step();
            if (!SameWrittenTarget(left[index], right[index], work, agreement))
                return false;
        }
        return true;
    }

    // Lean: `aliasMemberListsAgree`, position by position.
    private static bool SameDeclarations(IReadOnlyList<Property> left, IReadOnlyList<Property> right, ValidationWork? work)
    {
        if (ReferenceEquals(left, right))
            return true;
        if (left.Count != right.Count)
            return false;
        for (var index = 0; index < left.Count; index++)
        {
            work?.Step();
            if (!SameMember(left[index], right[index], work))
                return false;
        }
        return true;
    }

    /// <summary>
    /// Whether two OWN DECLARATIONS of an alias are one member for the alias declaration rule: the same name,
    /// visibility and exposure (for a captured member, the same required names and owner depths), and an algorithm
    /// that is the same declaration (a builtin: the same builtin),
    /// compared like a block written in a target, whatever its body. Source spans and the property's own sharing
    /// identity take no part. Lean: <c>aliasMembersAgree</c>.
    /// </summary>
    internal static bool SameMember(Property left, Property right, ValidationWork? work = null)
        => ReferenceEquals(left, right)
            || (string.Equals(left.Name, right.Name, StringComparison.Ordinal)
                && left.IsPublic == right.IsPublic
                && left.Exposure == right.Exposure
                && (left.Exposure != PropertyExposure.LocalOnlyCapturedAncestorParameters
                    || (SameNames(left.RequiredAncestorParameters, right.RequiredAncestorParameters, work)
                        && SameOwnerDepths(OwnerDepths(left), OwnerDepths(right), work)))
                && (ReferenceEquals(left.Value, right.Value) || SameBlock(left.Value, right.Value)));

    // Called only for captured members. With no required names, absent and empty requirements both demand no owners.
    private static IReadOnlyList<CapturedParameterRequirement>? OwnerDepths(Property property)
        => property.CaptureRequirements is { } requirements
            && (requirements.Count > 0 || property.RequiredAncestorParameters.Count > 0)
            ? requirements
            : null;

    private static bool SameOwnerDepths(IReadOnlyList<CapturedParameterRequirement>? left,
        IReadOnlyList<CapturedParameterRequirement>? right, ValidationWork? work)
    {
        if (left is null || right is null)
            return left is null && right is null;
        if (left.Count != right.Count)
            return false;
        for (var index = 0; index < left.Count; index++)
        {
            work?.Step();
            if (!string.Equals(left[index].Name, right[index].Name, StringComparison.Ordinal)
                || Math.Max(left[index].OwnerDepth, -1) != Math.Max(right[index].OwnerDepth, -1))
                return false;
        }
        return true;
    }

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

        // The first field conflict in scan order, reported only if no written-target conflict follows it.
        private PreEvaluationAstViolation.AliasDeclarationFieldConflict? _fieldConflict;

        internal PreEvaluationAstViolation? Run(Expr root)
        {
            // Only a declaration presented with more than one target or more than one set of declaration
            // fields can need a context comparison. Shared subgraphs reaching only other declarations are
            // context-free.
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
            return _fieldConflict;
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
                if (!Evaluator.SameRepeatedCallableIdentity(first, alias))
                    continue;
                if (!SameWrittenTarget(first.Target, alias.Target, work))
                    return new(first.Target, alias.Target);
                // A written-target conflict anywhere outranks it: remember the first and scan on.
                if (_fieldConflict is null && FieldDifference(first, alias, work) is { } field)
                    _fieldConflict = new(alias.Target, field, first.IsReference);
                return null;
            }
            bindings.Add(alias);
            return null;
        }
    }
}

/// <summary>
/// The admission walk's PROOF that a graph holds no alias declaration conflict, of written targets or of
/// declaration fields (<see cref="AstStructuralPreflight.AdmittedProgramFacts.AliasDeclarationsAgree"/>): fed every
/// node of a complete walk, it remembers the first alias object of each declaration. An alias whose target, opens and
/// declaration lists are the same objects and whose kind is the same already agrees with it; any other requires a
/// comparison after structural admission.
/// </summary>
internal struct AliasDeclarationGate
{
    private Algorithm.Alias? _first;
    private Dictionary<DeclarationIdentity, Algorithm.Alias>? _firstOfDeclaration;

    /// <summary>Whether one declaration was seen with distinct target, opens or declaration list objects, or two kinds.</summary>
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
        if (ReferenceEquals(first.Target, next.Target) && first.IsReference == next.IsReference
            && ReferenceEquals(first.Opens, next.Opens) && ReferenceEquals(first.Properties, next.Properties))
            return;
        // The preflight tests references only. Compare target and field structure only on the already
        // admitted graph, where this second pass can rule out a merely rebuilt target, open or declaration list.
        if (candidates is null)
            MayConflict = true;
        else if (!candidates.Contains(declaration)
            && (!AliasDeclarationTargets.SameWrittenTarget(first.Target, next.Target, work)
                || AliasDeclarationTargets.FieldDifference(first, next, work) is not null))
        {
            MayConflict = true;
            candidates.Add(declaration);
        }
    }
}

/// <summary>
/// The declaration field, beyond the written target, in which two aliases of one binding differ (FWD-03, owner
/// decision of 2026-12-07, option 2), in the order the rule compares them
/// (<see cref="AliasDeclarationTargets.FieldDifference"/>). Lean: <c>AliasDeclarationField</c>.
/// </summary>
internal enum AliasDeclarationField
{
    /// <summary>The kind: a transparent reference or a structural forwarding carrier (<see cref="Algorithm.Alias.IsReference"/>).</summary>
    Kind,

    /// <summary>The alias's own <c>open</c> targets, in order.</summary>
    Opens,

    /// <summary>The alias's own declarations, in order (<see cref="AliasDeclarationTargets.SameMember"/>).</summary>
    Declarations,
}
