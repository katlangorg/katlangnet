using System.Numerics;
using System.Runtime.CompilerServices;

namespace KatLang;

/// <summary>
/// The part of a written declaration in which two algorithms of one declaration identity differ
/// (<see cref="WrittenDeclarations.Difference"/>), in the order the comparison reads them: an alias's target, kind, own
/// <c>open</c> targets and own declarations; a standalone algorithm's kind, parameters, output rows or branches, own
/// <c>open</c> targets and own declarations. Lean: <c>DeclarationField</c>.
/// </summary>
internal enum DeclarationField
{
    /// <summary>The written target of a callable alias.</summary>
    AliasTarget,

    /// <summary>An alias's kind: a transparent reference or a structural forwarding carrier (<see cref="Algorithm.Alias.IsReference"/>).</summary>
    AliasKind,

    /// <summary>An alias's own <c>open</c> targets, in order.</summary>
    AliasOpens,

    /// <summary>An alias's own declarations, in order.</summary>
    AliasDeclarations,

    /// <summary>The variant: an algorithm with output rows, a clause family or a callable alias.</summary>
    Kind,

    /// <summary>The parameter patterns of an algorithm with output rows.</summary>
    Parameters,

    /// <summary>The output rows of an algorithm with output rows.</summary>
    Output,

    /// <summary>The branches of a clause family: each pattern and the declaration of its body.</summary>
    Branches,

    /// <summary>A standalone algorithm's own <c>open</c> targets, in order.</summary>
    Opens,

    /// <summary>A standalone algorithm's own declarations, in order.</summary>
    Declarations,
}

/// <summary>
/// <b>THE ONE DECLARATION RULE</b> (owner decision of 2026-12-10, option B-2): ONE DECLARATION IDENTITY
/// (<see cref="Algorithm.Declaration"/>) IS ONE WRITTEN DECLARATION. A host may reuse a declaration, as one object
/// reached twice or as a record copy (<c>with</c>), which keeps the identity, and every identity the evaluator builds
/// for a callable, a declaring level, a provider or a cached owner reads that identity. So every algorithm of one
/// identity in a submitted program must be the same written declaration, compared as one whole wherever it is declared;
/// a program that holds two that differ is refused before evaluation
/// (<see cref="PreEvaluationAstViolation.DeclarationConflict"/>), and the host author corrects it by constructing the
/// changed algorithm anew (a fresh identity).
/// <para><b>The written declaration.</b> The comparison reads, in this order and stopping at the first difference:</para>
/// <list type="bullet">
/// <item>for two callable aliases: the written target, the kind (<see cref="Algorithm.Alias.IsReference"/>), the own
/// <c>open</c> targets, the own declarations;</item>
/// <item>for two standalone algorithms: the kind (an algorithm with output rows or a clause family), then the parameter
/// patterns (their shapes, names and kinds) and the output rows, or the branches (each pattern's shape, names, kinds
/// and literals, and the declaration of its body), then the own <c>open</c> targets, then the own declarations;</item>
/// <item>an alias against a standalone algorithm differs in kind.</item>
/// </list>
/// Rows, targets and <c>open</c> targets compare as written expressions (<see cref="SameWritten"/>). Own declarations
/// compare in order by name, visibility, exposure, owner metadata and the declared algorithm
/// (<see cref="SameMember"/>). A block written in an expression, a branch body and a declared algorithm compare by
/// their declaration identity and the scope they are pre-wired under, one scope object or none (a builtin: the same
/// builtin; <see cref="SameBlock"/>): the nested declaration is compared in its own right, and the scope a host wired
/// it under is part of the declaration that writes it, because the evaluator keeps a pre-wired <c>open</c> target's
/// parent and no key reads it (owner decision 2026-12-11, refusing the Codex review's finding 1). Nothing is
/// evaluated.
/// <para><b>Numeric literals.</b> A number written in an expression or a clause pattern is compared by its stored
/// Decimal128 representation, all 128 bits (<see cref="SameLiteralRepresentation"/>): <c>1</c> and <c>1.0</c>,
/// <c>1000</c> and <c>1e3</c>, <c>0</c> and <c>-0</c>, and NaNs of different sign or payload are different written
/// literals, and two identical representations, identical NaNs included, are one, whatever source spelling or
/// rendered text produced them. The rule decides admission only: the numeric equality <c>==</c> evaluates is
/// unchanged (<c>1 == 1.0</c> is <c>true</c>). Lean's literal is an <c>Int</c> with one representation per value, so
/// the Lean encoder refuses a number in a compared position whose representation is not the one its digits parse to;
/// the other representations are C#-only coverage.</para>
/// <para><b>What is not the written declaration.</b> The occurrence's own parent (its wiring) and arguments: one
/// algorithm runs under different parents, or with different arguments, and returns different results. Source spans; whether a parameter
/// list was written (<see cref="Algorithm.User.HasExplicitParameterList"/>), inferred-parameter provenance,
/// output-spreading markers, completed lookup facts and the other front-end marks; cache and activation state;
/// whether a graph shares a node or repeats it; and the storage of a list, of a property record or of an expression:
/// one built again with the same contents is the same written content. There are no views of a declaration.</para>
/// <para><b>Compiler output.</b> Every program the evaluator receives is compared, the source engine's own compiler
/// output included. The front end gives each elaboration that changed what its source wrote an identity of its own
/// that keeps a link to the written declaration (<see cref="FrontEndElaborations"/>), so a compiled program holds one
/// written declaration per identity like any program a host writes. A deferred placeholder
/// (<see cref="Algorithm.DeferredRegion"/>), whose body is unknown until it is materialized, is no occurrence, and a
/// body that joins the program after admission is not compared by admission; <see cref="Difference"/> is the
/// comparison such a body can be held to.</para>
/// Lean: <c>declarationConflict?</c> over <c>declarationOccurrencesExpr</c>, applied by <c>checkProgramAdmission</c>.
/// </summary>
internal static class WrittenDeclarations
{
    /// <summary>
    /// The first part of the written declaration in which <paramref name="next"/> differs from
    /// <paramref name="first"/>, two algorithms of one declaration identity; <c>null</c> when they are one written
    /// declaration. The two are compared as ONE WHOLE under one <see cref="WrittenAgreement"/>: a row, a pattern or a
    /// subexpression that several rows share is compared once, so the work is near-linear in the distinct nodes and
    /// edges of the two however they share. <paramref name="work"/> is the asker's cancellation countdown. Lean:
    /// <c>declarationDifference?</c>.
    /// </summary>
    internal static DeclarationField? Difference(Algorithm first, Algorithm next, ValidationWork? work = null,
        WrittenAgreement? agreement = null)
        => ReferenceEquals(first, next) ? null : Compare(new Occurrence(first), new Occurrence(next), work, agreement ?? new());

    /// <summary>Whether two algorithms of one declaration identity are ONE WRITTEN DECLARATION (<see cref="Difference"/>).</summary>
    internal static bool Same(Algorithm first, Algorithm next, ValidationWork? work = null)
        => Difference(first, next, work) is null;

    // One occurrence of a declaration identity: the algorithm and the own lists it is presented with. An algorithm
    // presents its own. A host-supplied parent scope that an algorithm owns (`ScopeCtx.Owner`) presents the scope's.
    private readonly record struct Occurrence(Algorithm Algorithm, IReadOnlyList<Expr> Opens, IReadOnlyList<Property> Properties)
    {
        internal Occurrence(Algorithm algorithm) : this(algorithm, algorithm.Opens, algorithm.Properties) { }
    }

    // The first difference of a pair in the order of the ranks (`Rank`), so it is the pair's lowest-ranked one. Two
    // callable aliases: the target, the kind, the own `open` targets, the own declarations. Any other pair: the own
    // declarations, the own `open` targets, then the body — the parameters and the output rows of two algorithms with
    // output rows, the branches of two clause families, otherwise the kind.
    private static DeclarationField? Compare(in Occurrence reference, in Occurrence occurrence, ValidationWork? work,
        WrittenAgreement agreement)
    {
        var (first, next) = (reference.Algorithm, occurrence.Algorithm);
        if (first is Algorithm.Builtin || next is Algorithm.Builtin)
        {
            // A builtin carries no declaration identity: it is its builtin and is never an occurrence.
            return null;
        }

        if (first is Algorithm.Alias a && next is Algorithm.Alias b)
        {
            if (!SameWritten(a.Target, b.Target, work, agreement))
                return DeclarationField.AliasTarget;
            if (a.IsReference != b.IsReference)
                return DeclarationField.AliasKind;
            if (!SameWrittenList(reference.Opens, occurrence.Opens, work, agreement))
                return DeclarationField.AliasOpens;
            return SameDeclarations(reference.Properties, occurrence.Properties, work) ? null : DeclarationField.AliasDeclarations;
        }

        if (!SameDeclarations(reference.Properties, occurrence.Properties, work))
            return DeclarationField.Declarations;
        if (!SameWrittenList(reference.Opens, occurrence.Opens, work, agreement))
            return DeclarationField.Opens;
        switch (first, next)
        {
            case (Algorithm.User u, Algorithm.User v):
                if (ReferenceEquals(u, v))
                    return null;
                if (!SameParameterPatterns(u.ParameterPatterns, v.ParameterPatterns, work, agreement))
                    return DeclarationField.Parameters;
                return SameWrittenList(u.Output, v.Output, work, agreement) ? null : DeclarationField.Output;
            case (Algorithm.Conditional c, Algorithm.Conditional d):
                return SameBranches(c.Branches, d.Branches, work, agreement) ? null : DeclarationField.Branches;
            default:
                return DeclarationField.Kind;
        }
    }

    /// <summary>
    /// THE ONE DECLARATION RULE of a submitted program: the algorithm, in admission order, that differs as a written
    /// declaration from the FIRST algorithm of its declaration identity in that order (the reference), or null.
    /// Admission order is the walk's: a node, its <c>open</c> targets, its declarations, its rows (an alias's target, a
    /// family's branch bodies), then its host-supplied parent scope, each node once. Occurrences are compared wherever
    /// they are declared: the declaring scope takes no part. A deferred placeholder
    /// (<see cref="Algorithm.DeferredRegion"/>) is no occurrence and contributes only its host parent. A host-supplied
    /// parent scope that an algorithm owns (<see cref="ScopeCtx.Owner"/>) is an occurrence of its owner, presented
    /// with the scope's own lists.
    /// <para><b>Which difference is reported</b> (<see cref="Rank"/>, the order of the admission checks this rule
    /// replaced): a differing alias target, wherever it is; failing that, the first alias that differs in kind, own
    /// <c>open</c> targets or own declarations; failing that, the first other algorithm that differs in its own
    /// declarations; failing that, the first one that differs in its own <c>open</c> targets; failing that, the first one
    /// that differs in kind, parameters, output rows or branches. A pair's first difference is its lowest-ranked one
    /// (<see cref="Difference"/>).</para>
    /// <para><b>Work.</b> One walk over the distinct nodes; each later algorithm of an identity is compared once with
    /// the reference, as one whole, and successful comparisons share one <see cref="WrittenAgreement"/>, so the work is
    /// near-linear in the nodes and edges of the graph whatever it shares.</para>
    /// Lean: <c>declarationConflict?</c> over <c>declarationOccurrencesExpr</c>.
    /// </summary>
    internal static PreEvaluationAstViolation.DeclarationConflict? FindFirstConflict(
        Expr root, ValidationWork? work, int nodeCountHint)
        => Scan(root, work, nodeCountHint, conflicting: null, levelNames: null, out _);

    /// <summary><see cref="FindFirstConflict"/> for a caller that evaluates nothing and keys nothing.</summary>
    internal static PreEvaluationAstViolation.DeclarationConflict? FindConflict(
        Expr root, ValidationWork? work = null, int nodeCountHint = 0)
        => Scan(root, work, nodeCountHint, conflicting: null, levelNames: null, out _);

    /// <summary>
    /// Whether every pair the admission walk left to compare (<see cref="DeclarationGate.Pairs"/>) is one written
    /// declaration: the rule's answer for a graph whose walk produced them, with no second walk of the graph. The
    /// walk held every occurrence against the first algorithm of its identity in the walk's own order and proved the
    /// others by their objects, and being one written declaration is an equivalence, so when every pair agrees every
    /// occurrence agrees with the first of its identity in admission order too: <see cref="FindFirstConflict"/> would
    /// return null. When a pair differs the answer is <c>false</c> and no conflict is
    /// chosen here: which one is reported is the scan's, in admission order. The pairs share one
    /// <see cref="WrittenAgreement"/>, so the work is near-linear in the distinct nodes and edges of the declarations
    /// compared. <paramref name="work"/> is the asker's cancellation countdown.
    /// </summary>
    internal static bool PairsAgree(IReadOnlyList<DeclarationPair> pairs, ValidationWork? work)
    {
        var agreement = new WrittenAgreement();
        for (var index = 0; index < pairs.Count; index++)
        {
            work?.Step();
            var (first, next) = pairs[index];
            if (Compare(new Occurrence(first), new Occurrence(next), work, agreement) is not null)
                return false;
        }

        return true;
    }

    /// <summary>
    /// <see cref="FindFirstConflict"/> for a caller that also owes THE
    /// DUPLICATE NAME RULE (<see cref="DuplicatePropertyNames"/>) and has no admission walk's answer to it. The levels
    /// that rule judges are exactly the algorithms and parent scopes this scan visits, so the scan asks each of them
    /// through <paramref name="levelNames"/>, the caller's per-list verdict table
    /// (<see cref="DuplicatePropertyNames.ListHoldsDuplicate"/>). When it returns no conflict it visited every level,
    /// and <paramref name="someLevelRepeatsName"/> is the complete answer: <c>false</c> proves the graph declares each
    /// name once, and <c>true</c> leaves the verdict to the ordered scan (<see cref="DuplicatePropertyNames.FindFirst"/>),
    /// which reads what this scan stored. A returned conflict precedes every duplicate, and the answer is then partial.
    /// </summary>
    internal static PreEvaluationAstViolation.DeclarationConflict? FindFirstConflictAskingLevels(
        Expr root, ValidationWork? work, int nodeCountHint, Evaluation.PropertyBindingIndexCache levelNames,
        out bool someLevelRepeatsName)
    {
        var conflict = Scan(root, work, nodeCountHint, conflicting: null, levelNames, out var facts);
        someLevelRepeatsName = facts.SomeLevelRepeatsName;
        return conflict;
    }

    /// <summary>
    /// Every declaration identity of the graph under <paramref name="root"/> that the rule refuses: one held by an
    /// algorithm that differs, as a written declaration, from the first algorithm of that identity; null when the graph
    /// holds the rule. The front end asks before it elaborates a graph that repeats a declaration
    /// (<see cref="StaticStructureOperation.ConflictingDeclarations"/>): such a declaration is the host's own change
    /// and keeps its one identity (<see cref="FrontEndElaborations"/>).
    /// </summary>
    internal static HashSet<DeclarationIdentity>? ConflictingDeclarations(Algorithm root, CancellationToken cancellationToken = default)
        => ScanConflicts(root, out _, cancellationToken);

    private static HashSet<DeclarationIdentity>? ScanConflicts(Algorithm root, out ScanFacts facts, CancellationToken cancellationToken)
    {
        var conflicting = new HashSet<DeclarationIdentity>();
        Scan(new Expr.AlgorithmExpr(root), CancellableWork(cancellationToken), nodeCountHint: 0, conflicting, levelNames: null,
            out facts);
        return conflicting.Count == 0 ? null : conflicting;
    }

    /// <summary>
    /// The identity table (<see cref="FrontEndElaborations"/>) of a pass that elaborates <paramref name="root"/> for no
    /// front-end operation, which would otherwise supply it (<see cref="StaticStructureOperation.NewElaborations"/>):
    /// a standalone analysis of a host-built or already elaborated tree. Null when the pass's output cannot hold one
    /// declaration twice: the graph shares no algorithm (<paramref name="sharesBodies"/>), repeats no declaration in
    /// two distinct algorithms and reaches no host-supplied parent scope, whose declarations the pass keeps as written.
    /// </summary>
    internal static FrontEndElaborations? StandaloneElaborations(Algorithm root, bool sharesBodies, CancellationToken cancellationToken = default)
    {
        var conflicting = ScanConflicts(root, out var facts, cancellationToken);
        return sharesBodies || facts.RepeatsDeclaration || facts.HoldsHostScope ? new(conflicting, cancellationToken) : null;
    }

    /// <summary>
    /// The countdown under which the front end's own uses of the comparison observe
    /// <paramref name="cancellationToken"/> (<see cref="ConflictingDeclarations"/>, <see cref="FrontEndElaborations"/>):
    /// one check per block of comparison work, as admission's (<see cref="ValidationWork"/>), recorded as no evaluator
    /// checkpoint. Null when the token cannot be cancelled.
    /// </summary>
    internal static ValidationWork? CancellableWork(CancellationToken cancellationToken)
        => cancellationToken.CanBeCanceled ? new ValidationWork(observations: null, cancellationToken) : null;

    /// <summary>
    /// The reporting rank of a difference, lowest first (<see cref="FindFirstConflict"/>), the order of the admission
    /// checks this rule replaced: 0 an alias's target; 1 an alias's kind, own <c>open</c> targets or own declarations;
    /// 3 another algorithm's own declarations; 4 its own <c>open</c> targets; 5 its kind, parameters, output rows or
    /// branches. Lean: <c>DeclarationField.rank</c>, whose rank 2 (a shared property identity) names a part the C# AST
    /// has not, and whose internal operation rule runs between ranks 3 and 4.
    /// </summary>
    internal static int Rank(DeclarationField field) => field switch
    {
        DeclarationField.AliasTarget => 0,
        DeclarationField.AliasKind or DeclarationField.AliasOpens or DeclarationField.AliasDeclarations => 1,
        DeclarationField.Declarations => 3,
        DeclarationField.Opens => 4,
        _ => 5,
    };

    // What one walk saw beside its conflicts. `SomeLevelRepeatsName`: a visited level declares one name twice (asked only
    // with a verdict table). `RepeatsDeclaration`: two distinct algorithms carry one declaration identity. `HoldsHostScope`:
    // an algorithm has a host-supplied parent scope.
    private struct ScanFacts
    {
        public bool SomeLevelRepeatsName;
        public bool RepeatsDeclaration;
        public bool HoldsHostScope;
    }

    // The state of one walk: the reference of each identity, and the conflict to report so far.
    private sealed class ScanState(ValidationWork? work, HashSet<DeclarationIdentity>? conflicting)
    {
        private readonly Dictionary<DeclarationIdentity, Occurrence> _first = [];
        private WrittenAgreement? _agreement;

        internal PreEvaluationAstViolation.DeclarationConflict? Reported { get; private set; }

        // Holds one occurrence against the reference of its identity. True when the reported conflict is final:
        // nothing outranks a differing alias target.
        internal bool Hold(DeclarationIdentity declaration, in Occurrence occurrence, ref ScanFacts facts)
        {
            if (!_first.TryGetValue(declaration, out var reference))
            {
                _first.Add(declaration, occurrence);
                return false;
            }

            if (!ReferenceEquals(reference.Algorithm, occurrence.Algorithm))
                facts.RepeatsDeclaration = true;
            if (conflicting?.Contains(declaration) == true)
                return false;
            if (Compare(reference, occurrence, work, _agreement ??= new()) is not { } field)
                return false;

            // A failed comparison may have joined unequal nodes before checking their children: the comparisons that
            // follow start a fresh agreement.
            _agreement = null;
            if (conflicting is not null)
                conflicting.Add(declaration);
            else if (Reported is null || Rank(field) < Rank(Reported.Field))
            {
                Reported = new(field, reference.Algorithm, occurrence.Algorithm);
                return Rank(field) == 0;
            }

            return false;
        }
    }

    // THE ONE WALK of the rule. Without `conflicting` it returns the conflict to report. With it, it records every
    // conflicting declaration instead and returns null. With `levelNames` it also asks every level it visits whether it
    // repeats a name.
    private static PreEvaluationAstViolation.DeclarationConflict? Scan(
        Expr root, ValidationWork? work, int nodeCountHint, HashSet<DeclarationIdentity>? conflicting,
        Evaluation.PropertyBindingIndexCache? levelNames, out ScanFacts facts)
    {
        facts = default;
        var nameWork = new DuplicateScanWork(work?.CancellationToken ?? default);
        var visited = new HashSet<object>(nodeCountHint, ReferenceEqualityComparer.Instance);
        var state = new ScanState(work, conflicting);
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
                    PushBundle(pending, bundle, work);
                    break;
                case ScopeCtx scope:
                    // Lean `declarationOccurrencesScope`: the level, its opens, its declarations, then its parent.
                    if (levelNames is not null && DuplicatePropertyNames.ListHoldsDuplicate(scope.Properties, levelNames, ref nameWork))
                        facts.SomeLevelRepeatsName = true;
                    if (scope.Owner is { DeferredRegion: null, Declaration: { } owned } owner
                        && state.Hold(owned, new(owner, scope.Opens, scope.Properties), ref facts))
                        return state.Reported;
                    PushParent(pending, scope.Parent);
                    PushProperties(pending, scope.Properties, work);
                    PushExpressions(pending, scope.Opens, work);
                    break;
                case Algorithm algorithm:
                    // Lean `declarationOccurrencesAlgorithm`: the algorithm itself, its opens, its declarations, its rows
                    // (an alias's target, a family's branch bodies), then its parent.
                    if (algorithm.Parent is not null)
                        facts.HoldsHostScope = true;
                    PushParent(pending, algorithm.Parent);
                    if (algorithm.DeferredRegion is not null)
                        break;
                    if (levelNames is not null && DuplicatePropertyNames.ListHoldsDuplicate(algorithm.Properties, levelNames, ref nameWork))
                        facts.SomeLevelRepeatsName = true;
                    if (algorithm.Declaration is { } declaration && state.Hold(declaration, new(algorithm), ref facts))
                        return state.Reported;

                    switch (algorithm)
                    {
                        case Algorithm.User user:
                            PushBundle(pending, user.Output, work);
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
        return state.Reported;
    }

    private static void PushParent(Stack<object> pending, ScopeCtx? parent)
    {
        if (parent is not null)
            pending.Push(parent);
    }

    // A bundle's own slots, then its tail as ONE node, which the walk visits once: FE-3 gives the lifted calls of K owners
    // bundles of their own over one shared L-wide tail, which is O(K + L) to walk, not O(K * L)
    // (AstStructuralPreflight.TryGetChild reads the tail as one child for the same reason). The nodes are visited in the
    // order of the flattened slots.
    private static void PushBundle(Stack<object> pending, OutputBundle bundle, ValidationWork? work)
    {
        if (bundle.Tail is { } tail)
            pending.Push(tail);
        PushExpressions(pending, bundle.Head, work);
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

    // ── Written expressions ────────────────────────────────────────────────────────────────────────

    /// <summary>
    /// Whether two expressions are ONE WRITTEN EXPRESSION: the same structure, compared field by field as the Lean
    /// encoder reads it (source positions and front-end metadata take no part), where an algorithm written in it is the
    /// same block exactly when it is the same declaration (a builtin: the same builtin), and a numeric literal
    /// anywhere in the structure is the same literal exactly when it stores the same representation
    /// (<see cref="SameLiteralRepresentation"/>). With an <paramref name="agreement"/> the pair joins a larger
    /// comparison: what an earlier part already took to agree is never compared again. Without one, each pair of
    /// nodes is compared once. <paramref name="work"/> is the asker's cancellation countdown. Lean:
    /// <c>writtenExprsAgree</c>.
    /// </summary>
    internal static bool SameWritten(Expr left, Expr right, ValidationWork? work = null, WrittenAgreement? agreement = null)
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
    /// Whether two WRITTEN numeric literals are one literal: the same stored Decimal128 representation, all 128 bits.
    /// The representation carries what a numeric value does not: the quantum (<c>1</c> and <c>1.0</c>, <c>1000</c> and
    /// <c>1e3</c>), the sign of a zero (<c>0</c> and <c>-0</c>) and a NaN's sign and payload. So two literals of one
    /// value can differ, and two identical NaNs are one literal. This compares written data and evaluates nothing; the
    /// numeric equality <c>==</c> evaluates is Decimal128 value equality and is not this comparison
    /// (<c>1 == 1.0</c> is <c>true</c>).
    /// </summary>
    internal static bool SameLiteralRepresentation(Decimal128 left, Decimal128 right)
        => Unsafe.BitCast<Decimal128, UInt128>(left) == Unsafe.BitCast<Decimal128, UInt128>(right);

    // A written block is its declaration and the scope it is pre-wired under, one scope object or none (Lean:
    // `Expr.writtenTargetView` and `sameBlockWiring`, whose host levels are one scope exactly when they carry one host
    // token, the token the encoder gives one ScopeCtx object); a builtin has neither and is its builtin.
    internal static bool SameBlock(Algorithm left, Algorithm right)
        => left is Algorithm.Builtin builtin
            ? right is Algorithm.Builtin other && builtin.Id == other.Id
            : right is not Algorithm.Builtin && left.Declaration is { } declaration && ReferenceEquals(declaration, right.Declaration)
                && ReferenceEquals(left.Parent, right.Parent);

    // Lean: `writtenExprListsAgree`, position by position.
    internal static bool SameWrittenList(IReadOnlyList<Expr> left, IReadOnlyList<Expr> right, ValidationWork? work,
        WrittenAgreement? agreement = null)
    {
        if (ReferenceEquals(left, right))
            return true;
        if (left.Count != right.Count)
            return false;
        for (var index = 0; index < left.Count; index++)
        {
            work?.Step();
            if (!SameWritten(left[index], right[index], work, agreement))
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

    // ── Own declarations ───────────────────────────────────────────────────────────────────────────

    // Lean: `declarationMemberListsAgree`, position by position.
    internal static bool SameDeclarations(IReadOnlyList<Property> left, IReadOnlyList<Property> right, ValidationWork? work)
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
    /// Whether two OWN DECLARATIONS are one member: the same name, visibility and exposure (for a captured member, the
    /// same required names and owner depths), and an algorithm that is the same declaration pre-wired under the same
    /// scope object or none (a builtin: the same builtin; <see cref="SameBlock"/>), whatever its body: the declared
    /// algorithm is compared in its own right. Source spans and the
    /// property record's own storage take no part. Lean: <c>declarationMembersAgree</c>.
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

    // ── Parameters and branches ────────────────────────────────────────────────────────────────────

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

    // Lean: `declarationBranchesAgree`, each branch's pattern by `reprStr` and its body like a written block (its
    // declaration and the scope it is pre-wired under).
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
            if (!SameBlock(a.Body, b.Body) || !SamePattern(a.Pattern, b.Pattern, work, agreement))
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
                Pattern.LitInt number => b is Pattern.LitInt other && SameLiteralRepresentation(number.Value, other.Value),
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
}


/// <summary>
/// The admission walk's PROOF that a graph holds the one declaration rule
/// (<see cref="AstStructuralPreflight.AdmittedProgramFacts.DeclarationsAgree"/>): fed every node of a complete walk, it
/// remembers the first algorithm of each declaration identity. A later algorithm of the same variant whose written
/// fields are the same objects, or lists that are both empty (an alias: target, kind, <c>open</c> targets and
/// declarations; an algorithm with output rows: parameter patterns, rows, <c>open</c> targets and declarations; a clause
/// family: branches, <c>open</c> targets and declarations), already agrees with it. Any other requires the comparison of
/// <see cref="WrittenDeclarations"/> after structural admission, which reads contents: the object test here only lets
/// an unchanged field skip it. The walk keeps each such algorithm with the first one of its identity
/// (<see cref="Pairs"/>), and the comparison of those pairs alone decides whether the graph holds the rule
/// (<see cref="WrittenDeclarations.PairsAgree"/>): a graph that rebuilds lists is not walked a second time. A parent
/// scope that an algorithm owns (<see cref="ScopeCtx.Owner"/>) presents that algorithm's identity too: one that
/// presents its owner's own lists is held as its owner, and any other leaves the whole graph to the scan
/// (<see cref="MayConflict"/>).
/// </summary>
internal struct DeclarationGate
{
    private Algorithm? _first;
    private Dictionary<DeclarationIdentity, Algorithm>? _firstOfDeclaration;
    private List<DeclarationPair>? _pairs;

    /// <summary>Whether an owned parent scope presents lists that are not its owner's objects: the walk proves nothing.</summary>
    internal bool MayConflict { get; private set; }

    /// <summary>
    /// Each algorithm the walk could not prove by its objects, with the first algorithm of its identity, in the walk's
    /// order; null when there is none, and when the walk proves nothing (<see cref="MayConflict"/>).
    /// </summary>
    internal readonly IReadOnlyList<DeclarationPair>? Pairs => MayConflict ? null : _pairs;

    internal void Note(object node)
    {
        if (MayConflict)
            return;
        if (node is ScopeCtx { Owner: { DeferredRegion: null, Declaration: not null } owner } scope)
        {
            // An evaluator-wired level presents its owner's lists. Any other needs the comparison.
            if (SameList(scope.Opens, owner.Opens) && SameList(scope.Properties, owner.Properties))
                Hold(owner);
            else
                MayConflict = true;
            return;
        }

        if (node is Algorithm { DeferredRegion: null, Declaration: not null } algorithm)
            Hold(algorithm);
    }

    private void Hold(Algorithm algorithm)
    {
        var declaration = algorithm.Declaration!;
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
        if (!SameObjects(first, next))
            (_pairs ??= []).Add(new(first, next));
    }

    private static bool SameObjects(Algorithm first, Algorithm next)
        => ReferenceEquals(first, next) || ((first, next) switch
        {
            (Algorithm.Alias a, Algorithm.Alias b) => ReferenceEquals(a.Target, b.Target) && a.IsReference == b.IsReference,
            (Algorithm.User a, Algorithm.User b) => SameList(a.ParameterPatterns, b.ParameterPatterns) && SameList(a.Output, b.Output),
            (Algorithm.Conditional a, Algorithm.Conditional b) => SameList(a.Branches, b.Branches),
            _ => false,
        } && SameList(first.Opens, next.Opens) && SameList(first.Properties, next.Properties));

    private static bool SameList<T>(IReadOnlyList<T> left, IReadOnlyList<T> right)
        => ReferenceEquals(left, right) || (left.Count == 0 && right.Count == 0);
}

/// <summary>
/// Two algorithms of one declaration identity that the admission walk left to the comparison
/// (<see cref="DeclarationGate.Pairs"/>): the first one the walk met, and a later one that holds a written field in
/// another object.
/// </summary>
internal readonly record struct DeclarationPair(Algorithm First, Algorithm Next);

/// <summary>
/// <b>ONE DECLARATION IDENTITY, ONE WRITTEN DECLARATION IN COMPILED PROGRAMS</b> (owner decisions of 2026-12-09,
/// option 2, and 2026-12-10, option B-2). A front-end pass rewrites declarations, and what it publishes can hold one
/// declaration more than once: it elaborates a written body that several binding regions reach (SHARED-GRAPH-1) once
/// per region, and two regions can elaborate it differently (<c>S = F + 0</c>, held by a level whose <c>F</c> takes one
/// argument and by a level whose <c>F</c> takes two, becomes <c>S(x)</c> in one and <c>S(y, z)</c> in the other, and a
/// member that captures at two depths is declared with two owner depths); and the program keeps, as written, whatever
/// the pass does not elaborate, such as the declarations of a host-supplied parent scope, beside its elaboration of the
/// same algorithm. So an identity names one written declaration in what a pass publishes, by ONE RULE applied to every
/// elaboration, the root's included, before the pass publishes, memoizes or embeds it:
/// <list type="bullet">
/// <item>An elaboration that is its SOURCE's written declaration (<see cref="WrittenDeclarations.Same"/>; the source is
/// what the pass elaborated) keeps its source's identity.</item>
/// <item>An elaboration that changed what its source wrote receives an ELABORATION IDENTITY of the same written
/// declaration (<see cref="DeclarationIdentity.NewElaboration"/>, <see cref="Algorithm.WithElaborationIdentity"/>):
/// the identity of the pass's first changed elaboration of that declaration when the two agree, otherwise a fresh
/// one.</item>
/// </list>
/// The input's algorithms of one identity are one written declaration, so every algorithm the pass publishes under an
/// identity of the input (kept as written, or elaborated unchanged) is that declaration, and every algorithm under an
/// identity the pass gave agrees with the first one that received it: the compiled program holds the one declaration
/// rule (<see cref="WrittenDeclarations"/>) whenever the program the pass received does, whichever occurrences the pass
/// elaborated, and the evaluator judges it with no exemption. A pass produces a declaration after the declarations
/// written in it, so a block written in its rows and an algorithm it declares already carry their own identities when
/// it is compared: a declaration that holds one the pass gave another identity is a changed declaration.
/// <para><b>The host's own change.</b> A declaration the program the front end received ALREADY holds in two written
/// forms (<see cref="StaticStructureOperation.ConflictingDeclarations"/>: a <c>with</c> copy that changed it) is not
/// elaborated into this: the passes give its elaborations no identity, so the change they keep is judged as the host
/// wrote it and admission refuses the compiled program as it refuses that input. A change of what a pass computes anew
/// does not survive the passes: the exposure pass classifies every member itself (its exposure kind and the ancestor
/// parameters it requires), so two forms that differ only in a member's classification compile to one written
/// declaration, which admission admits.</para>
/// <para><b>The written link.</b> The link to the written declaration (<see cref="DeclarationIdentity.Written"/>) is what
/// the front end's static structure keys read (<see cref="OpenProviderIdentity.DeclarationOf"/>, a scope's
/// <see cref="ElaboratedPropertyScope.OwnerDeclaration"/>), so every elaboration of one written declaration is one static
/// declaration, and spans, diagnostics and provenance, which the copy keeps, point at the one written declaration however
/// many identities its elaborations hold. Evaluation and admission read the identity itself.</para>
/// <para><b>Work.</b> An elaboration is compared with its source and with at most one earlier elaboration, each as one
/// whole (<see cref="WrittenDeclarations.Difference"/>), so the work is near-linear in what the pass produces, and it
/// observes the operation's cancellation; two later elaborations that agree with each other but not with the first
/// changed one therefore hold distinct identities, which the rule allows. A pass keeps this table only when its output
/// can hold one declaration twice (<see cref="StaticStructureOperation.MayHoldOneDeclarationTwice"/>,
/// <see cref="WrittenDeclarations.StandaloneElaborations"/>): a parsed program holds each declaration once and
/// elaborates it once, so its passes give no identity and compare nothing.</para>
/// </summary>
internal sealed class FrontEndElaborations(IReadOnlySet<DeclarationIdentity>? conflicting, CancellationToken cancellationToken = default)
{
    // Per declaration the pass elaborated: its first elaboration that changed what was written, under the identity it received.
    private readonly Dictionary<DeclarationIdentity, Algorithm> _changed = [];
    private readonly ValidationWork? _work = WrittenDeclarations.CancellableWork(cancellationToken);

    /// <summary>
    /// <paramref name="elaboration"/>, the pass's elaboration of <paramref name="source"/>, under its declaration identity:
    /// unchanged when it is its source's written declaration, or when the input already holds its declaration in two
    /// written forms; otherwise a copy under the identity of the pass's first changed elaboration of that declaration
    /// when the two agree, or under a fresh elaboration identity of the same written declaration. A builtin and a
    /// deferred placeholder are returned unchanged: neither is an occurrence of a declaration.
    /// </summary>
    internal T Identify<T>(Algorithm source, T elaboration) where T : Algorithm
    {
        if (elaboration is Algorithm.Builtin || elaboration.DeferredRegion is not null
            || elaboration.Declaration is not { } declaration || !ReferenceEquals(declaration, source.Declaration))
            return elaboration;
        // The host's own change of a written declaration keeps its identity: admission refuses what of it the passes keep.
        if (conflicting?.Contains(declaration) == true || WrittenDeclarations.Same(source, elaboration, _work))
            return elaboration;
        if (_changed.TryGetValue(declaration, out var first))
        {
            return (T)elaboration.WithElaborationIdentity(WrittenDeclarations.Same(first, elaboration, _work)
                ? first.Declaration!
                : declaration.NewElaboration());
        }

        var identified = (T)elaboration.WithElaborationIdentity(declaration.NewElaboration());
        _changed.Add(declaration, identified);
        return identified;
    }
}

/// <summary>
/// What comparisons of written declarations have taken to agree so far (<see cref="WrittenDeclarations.Difference"/>):
/// a union-find over the compared nodes (expressions, patterns and pattern lists, by reference). A pair is compared
/// only when the two nodes are not yet in one class, and is then merged before its parts are compared, so a comparison
/// merges at most once per distinct node and reads each merged node's parts once: near-linear in the nodes and edges of
/// the two declarations, whatever they share and however differently the two sides share it (a set of visited PAIRS
/// can meet one node paired with many). The answer is the pairwise comparison's: every merged pair has had its own
/// fields compared and its parts queued, so a comparison that finishes has shown the two unfoldings equal, and one
/// that meets a difference stops at once. Successful comparisons can share the agreement during one scan of an
/// immutable graph. After a difference the classes are unproven and the scan discards the agreement.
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
