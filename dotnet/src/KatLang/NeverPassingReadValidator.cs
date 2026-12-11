namespace KatLang;

/// <summary>
/// THE NEVER-PASSING READ (owner decision of 2026-12-09, Option B; Lean <c>neverPassingReads</c>, § Reads that can
/// never pass). A read that can never pass its owner's access check is a program error, reported before the program
/// runs like an unknown name or a missing member: laziness still decides WHEN evaluation happens, but it no longer
/// lets a program that is wrong as written succeed because the wrong part is never evaluated.
/// <para>WHAT IS JUDGED, each check at the site the evaluator makes it (RES-08's check sites):</para>
/// <list type="bullet">
/// <item>(a) every member a WRITTEN DOT PATH selects from a statically known declaration — reached directly
/// (<c>G.F</c>), through transparent references to declarations (<c>R = G</c>, then <c>R.F</c>) or through the
/// member an <c>open</c> provides for its head — checked where the path is written: a row, a property body (option C:
/// a path written in a member's body is checked in that body), an unused branch or property, a callee or an argument, a
/// loop step, an <c>.Algorithm</c> member step, a hoisted deconstruction source (its written owner's rows) and a
/// transparent reference's own row (the reference's own scope, where a value crossing checks it, RES-08 (d));</item>
/// <item>(c) the member an <c>open</c> provides for a name written alone, checked where the name is written;</item>
/// <item>(b) every member an <c>open</c> target's walk selects — its dotted steps, and the target walk of each
/// transparent reference it reads through — checked at the level that writes the <c>open</c>, the level a lookup
/// consults.</item>
/// </list>
/// <para>A check CAN NEVER PASS when a requirement of the checked member (Lean's exposure judgment, Q-59, gives them)
/// names a parameter or clause binder whose owner is not lexically around the check's site: the level that binds it
/// lies on the member's declaring chain below the first level that chain shares with the site's, so no activation of
/// the owner can be on the site's lexical chain (the check <see cref="PropertyExposureResolver"/> charges nothing for,
/// owner decision Q1). Owners are compared by declaration (<see cref="ElaboratedPropertyScope.OwnerDeclaration"/>).
/// Every requirement names its owner BY ITS DEPTH, as Lean's <c>Located.impossibleRequirement?</c> and the evaluator's
/// access check read it, and never by its name, which a nearer level may bind too (a shadowing binding): the depth
/// counts the evaluator's levels, which this walk's chain stands for level for level except at a clause branch body,
/// one level here (it carries the branch pattern) and two for the evaluator (the body and its binder level).</para>
/// <para>EVERY FINDING IS REPORTED: at the read's written span, else at the NEAREST ENCLOSING POSITION the walk holds —
/// the alias row, the innermost enclosing written declaration (including the selected clause of a family), or the
/// import site of the module content the read lies in (<see cref="ImportSite"/>: module content carries no
/// locations). A deferred region retains its enclosing position until its body is judged. A read
/// none of them locates is reported without a position, never dropped. A read without a span of its own reaches this
/// walk only as module content or as host content in a deferred region's raw body (a host edits the tree a front-end
/// entry returned before the region is selected): the public front-end entries take source text, a host-built tree
/// evaluated through <see cref="Evaluator"/> is never judged here (it is the evaluator's), and elaboration synthesizes no
/// such read (a deconstruction helper's names are owned by their level, a synthesized <c>load</c> is a builtin).</para>
/// <para>WHAT STAYS AT RUN TIME: a receiver known only when the program runs (a parameter, a call result, a value
/// <c>.Algorithm</c>, <c>Cap</c> or another operation produces), a dot edge that selects no declared member (its miss
/// route), the lexical fallback of an edge (taken only on a miss), a host-built tree, a detached exported evaluation
/// and a retained alias cell: the evaluator's refusal is the safety net for all of them.</para>
/// <para>AN ALIAS ROW IS JUDGED WHERE IT IS WRITTEN (owner decision of 2026-12-10, Decision 1). A transparent
/// reference's own row is a written path like any other, judged in the reference's own scope whatever reads the
/// reference — nothing, a value read, or an <c>open</c>, one written inside the owner or inside a deferred module
/// region included — and an <c>open</c> walk through the reference is judged where that <c>open</c> is written (b).
/// The two judgments are independent and neither rescues the other: <c>A = G.F</c> written outside <c>G</c> is refused
/// at the row although <c>open A</c> written inside <c>G</c> would pass there. Every verdict depends only on the read
/// and its lexical chain; nothing elsewhere in the program sets a finding aside. A DEFERRED MODULE REGION (Decision 2)
/// is judged when it materializes, before any of its body runs, because a module the region opens can supply a name
/// its body writes.</para>
/// <para>The walk runs after exposure resolution, over the classified tree, with the scope regions of
/// <see cref="OpenProviderValidator"/>: a user algorithm's or alias's body is one level, a clause family's own open
/// list one level above its branch bodies, an inline open-target block a region at the prelude, a loaded module
/// rooted at the prelude, a hoisted deconstruction source the rows of its written owner. It is DAG-safe (one visit per
/// node per level) and records no traversal observation.</para>
/// </summary>
internal sealed class NeverPassingReadValidator : AstWalker
{
    private readonly DiagnosticBag _diagnostics;
    private readonly Dictionary<ElaboratedPropertyScope, HashSet<object>> _visited = new(ReferenceEqualityComparer.Instance);
    private readonly Dictionary<StaticScopeKey, HashSet<object>> _completedVisited = new(ReferenceEqualityComparer.Instance);
    private readonly HashSet<(SourceSpan, string)> _reported = [];
    // A read without a span of its own (module or host content) is reported once per node, at the nearest enclosing
    // position, which several such reads may share.
    private readonly HashSet<Expr> _reportedPositionlessReads = new(ReferenceEqualityComparer.Instance);
    private ElaboratedPropertyScope _scope;
    private Pattern? _branchPattern;
    private CompletedStructureContext? _enteringCompleted;
    private Pattern? _enteringPattern;
    // The nearest enclosing position of a read without a span of its own (see the class remarks): the innermost written
    // declaration or import site the walk is inside, or the import site a deferred region's body was reached under.
    private SourceSpan? _position;
    private Property? _enclosingProperty;
    private ModuleUnitRegistry? _completedModules;
    // Whether the walk judges a materialized deferred region's body (MaterializedStructure).
    private bool _inRegion;

    /// <summary>
    /// Why one check can never pass: the requirement's parameter and the level of its owner, and whether that owner is a
    /// clause branch's body level rather than its binder level (both are one level of this walk).
    /// </summary>
    private readonly record struct Failure(string Parameter, ElaboratedPropertyScope Owner, bool OwnerIsBranchBody);

    private NeverPassingReadValidator(DiagnosticBag diagnostics, ElaboratedPropertyScope parentScope, SourceSpan? position,
        CancellationToken cancellationToken)
    {
        _diagnostics = diagnostics;
        _scope = parentScope;
        _position = position;
        CancellationToken = cancellationToken;
    }

    protected override bool VisitsExplicitParameterDeclarations => false;

    // SHARED-DAG RULE (AstWalker audit): this walker reads nothing from a clause head, so the per-path head walk is skipped.
    public override void VisitPattern(Pattern pattern) { }

    /// <summary>
    /// Judges every read of a completed, classified program tree against the prelude-rooted chain and records the
    /// enclosing positions of deferred branches, whose loaded bodies may later introduce local-only members.
    /// </summary>
    internal static void Validate(Algorithm root, DiagnosticBag diagnostics, HostOperations? hostOperations,
        CancellationToken cancellationToken = default)
    {
        if (!RequiresWalk.Holds(root, cancellationToken)) return;
        var completed = AnalyzedStaticStructures.ForBoundAst(root, hostOperations, cancellationToken: cancellationToken).Facts;
        var prelude = completed?.Prelude ?? hostOperations?.SemanticPreludeAlgorithm ?? BuiltinRegistry.SharedSemanticPreludeAlgorithm;
        var validator = new NeverPassingReadValidator(diagnostics,
            ElaboratedScopeLookup.CreateScope(prelude, memberIndexes: new OpenMemberIndexCache(observations: null),
                completedContext: completed?.Context(completed.PreludeKey)),
            position: null, cancellationToken);
        validator.VisitAlgorithm(root);
    }

    /// <summary>
    /// Judges a materialized deferred branch body under the chain recorded at its branch, from the import site the
    /// region recorded for the body or its enclosing declaration in the current document. A module an earlier operation
    /// completed is not judged again. The body is always walked: the local-only members it reads may be declared on the
    /// recorded chain, outside the body, where a scan of the body alone would not find them.
    /// </summary>
    internal static void Validate(Algorithm root, DiagnosticBag diagnostics, ElaboratedPropertyScope parentScope,
        SourceSpan? enclosingPosition, ModuleUnitRegistry? completedModules,
        CancellationToken cancellationToken = default)
    {
        var validator = new NeverPassingReadValidator(diagnostics, parentScope, enclosingPosition, cancellationToken)
        {
            _completedModules = completedModules,
            _inRegion = true,
        };
        validator.VisitAlgorithm(root);
    }

    private bool FirstVisit(object node)
    {
        if (!_visited.TryGetValue(_scope, out var nodes))
            _visited[_scope] = nodes = new(ReferenceEqualityComparer.Instance);
        return nodes.Add(node);
    }

    public override void VisitAlgorithm(Algorithm algorithm)
    {
        FrontEndStack.Ensure();
        CancellationToken.ThrowIfCancellationRequested();
        // A deferred region's provisional body is judged when it materializes, under the chain recorded at its branch.
        if (algorithm.DeferredRegion is { } region)
        {
            region.RecordNeverPassingReadPosition(_position);
            return;
        }

        // ONE MODULE DECLARATION, JUDGED ONCE PER PROGRAM (Q-32 I-U), as OpenProviderValidator: a module an earlier
        // error-free operation completed was judged there, in its own prelude-rooted region. This walk runs after
        // exposure, so the tree holds the module's CLASSIFIED declaration (ModuleUnitRegistry.HasCompletedClassification).
        if (algorithm.IsModuleRoot && _completedModules?.HasCompletedClassification(algorithm) == true)
            return;

        // A loaded module (Q-31 H-P) is a source unit rooted at the prelude, wherever it is held.
        if (algorithm.IsModuleRoot && !ReferenceEquals(_scope, _scope.Root))
        {
            var holder = _scope;
            _scope = _scope.Root;
            try { VisitAlgorithm(algorithm); }
            finally { _scope = holder; }
            return;
        }

        var pattern = _branchPattern;
        _branchPattern = null;
        var completed = CompletedStructureContext.For(algorithm, _scope, pattern);
        if (completed is not null)
        {
            if (!_completedVisited.TryGetValue(completed.Key, out var nodes))
                _completedVisited[completed.Key] = nodes = new(ReferenceEqualityComparer.Instance);
            if (!nodes.Add(algorithm)) return;
        }
        else if (!FirstVisit(algorithm)) return;

        var savedCompleted = _enteringCompleted;
        var savedPattern = _enteringPattern;
        _enteringCompleted = completed;
        _enteringPattern = pattern;
        try { base.VisitAlgorithm(algorithm); }
        finally
        {
            _enteringCompleted = savedCompleted;
            _enteringPattern = savedPattern;
        }
    }

    /// <summary>The branch pattern of the body being entered, for its level alone (never a body nested in it).</summary>
    private Pattern? TakeEnteringPattern()
    {
        var pattern = _enteringPattern;
        _enteringPattern = null;
        return pattern;
    }

    protected override void VisitConditionalBranch(CondBranch branch)
    {
        var saved = _branchPattern;
        _branchPattern = branch.Pattern;
        try { VisitAlgorithm(branch.Body); }
        finally { _branchPattern = saved; }
    }

    protected override void VisitUserAlgorithm(Algorithm.User algorithm)
    {
        var saved = _scope;
        _scope = ElaboratedScopeLookup.CreateScope(algorithm, saved, completedContext: _enteringCompleted, branchPattern: TakeEnteringPattern());
        try
        {
            JudgeOpenTargets(algorithm.Opens);
            foreach (var open in algorithm.Opens) VisitOpenExpression(open);
            foreach (var property in algorithm.Properties) VisitProperty(property);
            foreach (var row in algorithm.Output) VisitExpr(row);
        }
        finally { _scope = saved; }
    }

    // A callable alias keeps its own body's opens and declarations: they are judged in its own scope like a user body's.
    // A transparent reference's own row is the path its value crossings check in that scope (RES-08 (d)), judged there
    // like any written path, whatever reads the reference (Decision 1).
    protected override void VisitAliasAlgorithm(Algorithm.Alias algorithm)
    {
        var saved = _scope;
        var savedPosition = _position;
        _scope = ElaboratedScopeLookup.CreateScope(algorithm, saved, completedContext: _enteringCompleted, branchPattern: TakeEnteringPattern());
        try
        {
            JudgeOpenTargets(algorithm.Opens);
            foreach (var open in algorithm.Opens) VisitOpenExpression(open);
            foreach (var property in algorithm.Properties) VisitProperty(property);
            _position = algorithm.Target.Span ?? _position;
            VisitExpr(algorithm.Target);
        }
        finally { _scope = saved; _position = savedPosition; }
    }

    protected override void VisitConditionalAlgorithm(Algorithm.Conditional algorithm)
    {
        var saved = _scope;
        _enteringPattern = null;
        if (algorithm.Opens.Count > 0)
        {
            _scope = ElaboratedScopeLookup.CreateScope(algorithm, saved, completedContext: _enteringCompleted);
            JudgeOpenTargets(algorithm.Opens);
            foreach (var open in algorithm.Opens) VisitOpenExpression(open);
        }

        var savedPosition = _position;
        var declarations = _enclosingProperty is { } property && ReferenceEquals(property.Value, algorithm)
            ? property.DeclarationSpans
            : null;
        try
        {
            for (var index = 0; index < algorithm.Branches.Count; index++)
            {
                _position = declarations is not null && index < declarations.Count ? declarations[index] : savedPosition;
                VisitConditionalBranch(algorithm.Branches[index]);
            }
        }
        finally { _scope = saved; _position = savedPosition; }
    }

    protected override void VisitProperty(Property property)
    {
        var saved = _position;
        var savedProperty = _enclosingProperty;
        _enclosingProperty = property;
        // A written declaration is the nearest enclosing position of what it holds: its first declaration span, which is
        // also the import site of a module it holds as its value (ImportSite.OfProperty). Module content has none.
        if (property.FirstDeclarationSpan is { } declared)
            _position = declared;
        try
        {
            // The hoisted right-hand side is evaluated and elaborated as rows of its written owner: its storage helper
            // is not a lexical scope, so a path written there is checked where the deconstruction is written.
            if (property.Value is Algorithm.User { IsAssignmentDeconstructionSource: true } source)
                foreach (var row in source.Output) VisitExpr(row);
            else VisitAlgorithm(property.Value);
        }
        finally { _position = saved; _enclosingProperty = savedProperty; }
    }

    /// <summary>
    /// An open target is no value read: its walk is judged where the level writes it (<see cref="JudgeOpenTargets"/>).
    /// Only an inline block it holds — a written <c>{ … }</c> head — is walked, as a region at the prelude.
    /// </summary>
    protected override void VisitOpenExpression(Expr expression)
    {
        if (expression.OpenTargetHead() is not Expr.AlgorithmExpr block) return;
        var saved = _scope;
        _scope = ElaboratedScopeLookup.OpenBlockHeadLevel(_scope);
        try { VisitExpr(block); }
        finally { _scope = saved; }
    }

    public override void VisitExpr(Expr expr)
    {
        FrontEndStack.Ensure();
        if (!FirstVisit(expr)) return;
        switch (expr)
        {
            case Expr.Resolve resolve:
                JudgeOpenedName(resolve);
                return;
            case Expr.DotCall dot:
                VisitDotCall(dot);
                return;
            case Expr.AlgorithmExpr block:
            {
                var saved = _position;
                if (ImportSite.OfBlock(block) is { } site)
                    _position = site;
                try { VisitAlgorithm(block.Algorithm); }
                finally { _position = saved; }
                return;
            }
            default:
                base.VisitExpr(expr);
                return;
        }
    }

    // A call argument bundle shared by several call nodes (FE-2) is visited once per scope region, like a shared node.
    private protected override void VisitCallArguments(OutputBundle arguments)
    {
        if (FirstVisit(arguments))
            base.VisitCallArguments(arguments);
    }

    /// <summary>
    /// A dot edge: a WRITTEN STATIC PATH (a name or block head and argumentless member steps, the last edge carrying
    /// arguments or none) is judged whole, here, where it is written; its arguments, and a block head's body, are walked
    /// on. Any other receiver — a parameter, a call result, an argument-bearing edge — is a value known only at run
    /// time: the receiver is walked and the edge is the evaluator's. The lexical fallback is never walked: it is taken
    /// only on a miss, which a static selection excludes and a runtime receiver may not reach.
    /// </summary>
    private void VisitDotCall(Expr.DotCall dot)
    {
        if (DecomposePath(dot) is { } path)
        {
            JudgeValuePath(path.Head, path.Edges);
            if (path.Head is Expr.AlgorithmExpr block)
                VisitExpr(block);
        }
        else VisitExpr(dot.Target);

        if (dot.Args is { } args)
            VisitCallArguments(args);
    }

    /// <summary>
    /// The written static path an edge ends: its head (a name or a block) and its edges, innermost first, every one but
    /// the last argumentless (Lean <c>Expr.staticAliasPath?</c> of the edge without its arguments). Null for an edge whose
    /// receiver chain reaches a parameter, a call or any other value.
    /// </summary>
    private static (Expr Head, List<Expr.DotCall> Edges)? DecomposePath(Expr.DotCall outer)
    {
        var edges = new List<Expr.DotCall> { outer };
        var current = outer.Target.UnwrapGraceOperand();
        while (current is Expr.DotCall { Args: null } inner)
        {
            edges.Add(inner);
            current = inner.Target.UnwrapGraceOperand();
        }

        if (current is not (Expr.Resolve or Expr.AlgorithmExpr)) return null;
        edges.Reverse();
        return (current, edges);
    }

    /// <summary>
    /// (a) The checks a written static path makes where it is written: the member an <c>open</c> provides for its head
    /// (a name the owner walk does not find), then each member its steps select from a statically known structure,
    /// followed through transparent references as the evaluator's receiver resolution follows them. The first check
    /// that can never pass is reported at its edge; a step that selects nothing statically ends the judgment.
    /// </summary>
    private void JudgeValuePath(Expr head, List<Expr.DotCall> edges)
    {
        var site = _scope;
        (Algorithm Structure, ElaboratedScopeLookup.StaticStructureScope Scope)? receiver;
        switch (head)
        {
            case Expr.Resolve(var name):
            {
                var owned = ElaboratedScopeLookup.SelectOwnedDeclaration(site, name, ElaboratedScopeLookup.OwnParameterBindings.Instance);
                if (owned.TryGetProperty(out var declaring, out var hit))
                {
                    receiver = ElaboratedScopeLookup.StaticStructureWithScopeAt(hit.Property.Value, declaring)
                        ?? MaterializedStructure(hit.Property.Value, declaring);
                    break;
                }

                if (owned.Kind != OwnedDeclarationKind.None || OpenedMember(site, name) is not { } opened) return;
                var provided = opened.Match.Hit.Property;
                if (NeverPassing(provided, opened.MemberLevel, site) is { } failure)
                {
                    Report(head.Span.HasValue ? head : edges[0], ProviderDescription(opened.Match), provided, failure);
                    return;
                }

                receiver = ElaboratedScopeLookup.StaticStructureWithScopeAt(opened.Match.Hit.Property.Value, opened.MemberLevel)
                    ?? MaterializedStructure(opened.Match.Hit.Property.Value, opened.MemberLevel);
                break;
            }
            case Expr.AlgorithmExpr(var block):
                receiver = ElaboratedScopeLookup.StaticStructureWithScopeAt(block, site) ?? MaterializedStructure(block, site);
                break;
            default:
                return;
        }

        foreach (var edge in edges)
        {
            CancellationToken.ThrowIfCancellationRequested();
            if (receiver is not { } known) return;
            if (ElaboratedScopeLookup.TryLookupProperty(known.Structure, edge.Name) is not { } member) return;
            var memberLevel = ElaboratedScopeLookup.BodyLevelOf(known.Structure, known.Scope.Level);
            if (NeverPassing(member.Property, memberLevel, site) is { } failure)
            {
                Report(edge, Evaluator.OpenExprName(edge.Target), member.Property, failure);
                return;
            }

            receiver = ElaboratedScopeLookup.StaticMemberStructure(known.Structure, known.Scope, edge.Name, member.Property.Value)
                ?? MaterializedStructure(member.Property.Value, memberLevel);
        }
    }

    /// <summary>(c) A name written alone that the owner walk does not find: the member an <c>open</c> provides for it.</summary>
    private void JudgeOpenedName(Expr.Resolve resolve)
    {
        var site = _scope;
        if (!site.HasOpensInChain) return;
        var owned = ElaboratedScopeLookup.SelectOwnedDeclaration(site, resolve.Name, ElaboratedScopeLookup.OwnParameterBindings.Instance);
        if (owned.Kind != OwnedDeclarationKind.None || OpenedMember(site, resolve.Name) is not { } opened) return;
        var provided = opened.Match.Hit.Property;
        if (NeverPassing(provided, opened.MemberLevel, site) is { } failure)
            Report(resolve, ProviderDescription(opened.Match), provided, failure);
    }

    /// <summary>
    /// The one member the first providing open level selects for <paramref name="name"/>, with the level that member is
    /// declared at (its provider's own body); null when no open provides it or the level provides it more than once.
    /// </summary>
    private static (OpenMemberMatch Match, ElaboratedPropertyScope MemberLevel)? OpenedMember(ElaboratedPropertyScope site, string name)
    {
        if (!site.HasOpensInChain || ElaboratedScopeLookup.SelectFirstOpenLevel(site, name).Single is not { } single) return null;
        return (single, ElaboratedScopeLookup.BodyLevelOf(single.Provider.Target, single.Provider.Level));
    }

    private static string ProviderDescription(OpenMemberMatch match)
        => match.Provider.Written is { } written ? Evaluator.OpenExprName(written) : "open";

    /// <summary>
    /// (b) Every target of the level the walk has just entered (<see cref="_scope"/>, the level that writes them and the
    /// one a lookup consults): its walk — the head by the direct lexical chain, each step a public member, and the
    /// target walk of every transparent reference it reads through — judged from that level. A target that resolves to
    /// nothing is <see cref="DiagnosticCode.UnresolvedOpenTarget"/>'s.
    /// </summary>
    private void JudgeOpenTargets(IReadOnlyList<Expr> opens)
    {
        foreach (var target in opens)
        {
            var head = target.OpenTargetHead(out var steps);
            var trail = new HashSet<Algorithm.Alias>(ReferenceEqualityComparer.Instance);
            if (WalkOpenPath(_scope, _scope, head, steps, isTarget: true, trail) is { } failure)
                Report(target, failure.Receiver, failure.Member, failure.Failure);
        }
    }

    private readonly record struct OpenFailure(string Receiver, Property Member, Failure Failure);

    /// <summary>
    /// The walk of an open target (<paramref name="isTarget"/>: public steps, the head by the direct lexical chain from
    /// the consulted level) or of a crossed reference's target (declared steps, the head from the reference's own
    /// scope), as the evaluator's open resolution makes it (Lean <c>openProvider</c>, <c>structureOf</c> in the open
    /// mode): every receiver that is a transparent reference is read through, and every check is made from
    /// <paramref name="site"/>. A reference met twice on one walk is the cycle the evaluator refuses, and ends the walk.
    /// The reference's own row is judged at its own site, independently (Decision 1).
    /// </summary>
    private OpenFailure? WalkOpenPath(ElaboratedPropertyScope site, ElaboratedPropertyScope from, Expr head,
        IReadOnlyList<string> steps, bool isTarget, HashSet<Algorithm.Alias> trail)
    {
        FrontEndStack.Ensure();
        Algorithm value;
        ElaboratedPropertyScope declaring;
        switch (head)
        {
            case Expr.Resolve(var name):
            {
                ElaboratedPropertyScope? found = null;
                PropertyLookupHit hit = default;
                for (var level = from; level is not null; level = level.Parent)
                {
                    if (level.TryLookupOwnProperty(name) is { } own) { found = level; hit = own; break; }
                }

                if (found is null) return null;
                value = hit.Property.Value;
                declaring = found;
                break;
            }
            case Expr.AlgorithmExpr(var block):
                value = block;
                declaring = isTarget ? ElaboratedScopeLookup.OpenBlockHeadLevel(from) : from;
                break;
            default:
                return null;
        }

        var text = head is Expr.Resolve(var headName) ? headName : "{ … }";
        foreach (var step in steps)
        {
            if (Cross(site, value, declaring, trail) is { } crossed) return crossed;
            if ((ElaboratedScopeLookup.StaticStructureWithScopeAt(value, declaring) ?? MaterializedStructure(value, declaring))
                is not { } known) return null;
            var member = isTarget
                ? ElaboratedScopeLookup.TryLookupPublicProperty(known.Structure, step)
                : ElaboratedScopeLookup.TryLookupProperty(known.Structure, step);
            if (member is null) return null;
            var memberLevel = ElaboratedScopeLookup.BodyLevelOf(known.Structure, known.Scope.Level);
            if (NeverPassing(member.Value.Property, memberLevel, site) is { } failure)
                return new OpenFailure(text, member.Value.Property, failure);
            value = member.Value.Property.Value;
            declaring = memberLevel;
            text += "." + step;
        }

        return Cross(site, value, declaring, trail);
    }

    /// <summary>Reads through <paramref name="value"/> when it is a transparent reference: its target walk, from its own scope.</summary>
    private OpenFailure? Cross(ElaboratedPropertyScope site, Algorithm value, ElaboratedPropertyScope declaring,
        HashSet<Algorithm.Alias> trail)
    {
        if (value is not Algorithm.Alias { IsReference: true } reference) return null;
        if (!trail.Add(reference)) return null;
        try
        {
            if (reference.Target.UnwrapGraceOperand() is not Expr target) return null;
            var head = target.OpenTargetHead(out var steps);
            if (head is not (Expr.Resolve or Expr.AlgorithmExpr)) return null;
            var own = ElaboratedScopeLookup.CreateScope(reference, declaring);
            return WalkOpenPath(site, own, head, steps, isTarget: false, trail);
        }
        finally { trail.Remove(reference); }
    }

    /// <summary>
    /// Why the access check of <paramref name="member"/>, declared at <paramref name="memberLevel"/>, can never pass
    /// from <paramref name="site"/>; null when it can. THE RULE (Lean <c>Located.impossibleRequirement?</c>): the first
    /// requirement, in their order, whose owner is not on the site's chain. A requirement's owner is the level its depth
    /// names — the number of the evaluator's levels from the member's declaring level to the one that binds it
    /// (<see cref="CapturedParameterRequirement.OwnerDepth"/>), the position the evaluator's access check walks — and
    /// never the nearest level binding its name, which may shadow it. The member's declaring chain is split at the first
    /// level it shares with the site's chain (by declaration, <see cref="OnChain"/>); the owner of a depth among the
    /// evaluator's levels below that split can never be active at the site, and one at or above it can.
    /// </summary>
    private static Failure? NeverPassing(Property member, ElaboratedPropertyScope memberLevel, ElaboratedPropertyScope site)
    {
        if (member.Exposure != PropertyExposure.LocalOnlyCapturedAncestorParameters) return null;
        // The evaluator's levels below the split, innermost first, each with the level of this walk that stands for it.
        // A clause branch body is ONE level here, carrying the branch pattern, and TWO for the evaluator: the body, then
        // its binder level (Lean `familyLevel`), which the body's binders are bound on. A family's own level directly
        // above one of its bodies (the level of the family's open list) is that binder level, counted with the body;
        // above a body judged without its pattern (a deferred region's, under its recorded family level) it is counted
        // itself. A hoisted deconstruction source's storage level, the evaluator's only other level this walk has no
        // level for, lies between a block written in the source and the source's written owner, which is on the chain
        // of every site that can select a member of that block: it is never below the split.
        List<(ElaboratedPropertyScope Level, bool BranchBody)>? below = null;
        ElaboratedPropertyScope? inner = null;
        for (var level = memberLevel; level is not null && !OnChain(level, site); inner = level, level = level.Parent)
        {
            below ??= [];
            if (level.BranchPattern is not null)
            {
                below.Add((level, true));
                below.Add((level, false));
            }
            else if (level.OwnerAlgorithm is not Algorithm.Conditional || inner?.BranchPattern is null)
                below.Add((level, false));
        }

        if (below is null) return null;
        if (member.CaptureRequirements is { } requirements)
        {
            foreach (var requirement in requirements)
            {
                // A negative depth is an owner off the declaring chain: no position, no requirement (Lean `declared`).
                if (requirement.OwnerDepth >= 0 && requirement.OwnerDepth < below.Count)
                {
                    var (owner, branchBody) = below[requirement.OwnerDepth];
                    return new Failure(requirement.Name, owner, branchBody);
                }
            }

            return null;
        }

        // A member no exposure resolution classified (a host-built declaration) has no positions: each owner is the
        // nearest level binding the name (Lean `declared` by `ownerIndex?`; the evaluator's RequiredParameterOwner).
        foreach (var name in member.RequiredAncestorParameters)
        {
            for (var level = memberLevel; level is not null; level = level.Parent)
            {
                if (!level.BindsParameter(name)) continue;
                if (below.Exists(entry => ReferenceEquals(entry.Level, level)))
                    return new Failure(name, level, OwnerIsBranchBody: false);
                break;
            }
        }

        return null;
    }

    /// <summary>Whether <paramref name="level"/> is a level of <paramref name="site"/>'s chain: the same level or the same declaration.</summary>
    private static bool OnChain(ElaboratedPropertyScope level, ElaboratedPropertyScope site)
    {
        for (var current = site; current is not null; current = current.Parent)
        {
            if (ReferenceEquals(current, level) || ReferenceEquals(current.OwnerDeclaration, level.OwnerDeclaration))
                return true;
        }

        return false;
    }

    /// <summary>
    /// Reports a read that can never pass — never dropped: at its written span (once per member, however many scope
    /// regions reach a shared node), else once per node at the nearest enclosing position (see the class remarks), else
    /// without a position.
    /// </summary>
    private void Report(Expr read, string receiver, Property member, Failure failure)
    {
        if (!(read.Span is { } written ? _reported.Add((written, member.Name)) : _reportedPositionlessReads.Add(read)))
            return;
        var span = read.Span ?? _position;
        // Lean names the owner by the property whose body the owner level is: a clause branch's body level has none.
        var owner = failure.OwnerIsBranchBody ? null : OwnerName(failure.Owner);
        _diagnostics.Add(new Diagnostic(Message(member.Name, receiver, failure.Parameter, owner), DiagnosticSeverity.Error, span)
        {
            Code = DiagnosticCode.LocalOnlyProperty,
        });
    }

    /// <summary>
    /// The refusal's wording: the member, the receiver it is read on, the parameter and its owner, as the evaluator's
    /// refusal names them, and that no call of the owner can be active where the read is written.
    /// </summary>
    internal static string Message(string member, string receiver, string parameter, string? owner)
        => owner is null
            ? $"Property '{member}' on `{receiver}` is local-only because it depends on parameter '{parameter}', and no call of its owner can be active where this read is written."
            : $"Property '{member}' on `{receiver}` is local-only because it depends on parameter '{parameter}' of `{owner}`, and no call of `{owner}` can be active where this read is written.";

    /// <summary>
    /// The name of the declaration whose body <paramref name="owner"/> is: the property of the enclosing level whose
    /// value is that body, or the clause family one of whose branch bodies it is. Null for a level nothing names.
    /// </summary>
    private static string? OwnerName(ElaboratedPropertyScope owner)
    {
        if (owner.OwnerAlgorithm is not { } body) return null;
        var declaration = owner.OwnerDeclaration;
        for (var level = owner.Parent; level is not null; level = level.Parent)
        {
            foreach (var hit in level.Properties)
            {
                var value = hit.Property.Value;
                if (Names(value, body, declaration)) return hit.Property.Name;
                if (value is Algorithm.Conditional family)
                    foreach (var branch in family.Branches)
                        if (Names(branch.Body, body, declaration)) return hit.Property.Name;
            }

            // Only the declaring level, or the family level above a branch body, can name it.
            if (level.OwnerAlgorithm is not Algorithm.Conditional) break;
        }

        return null;

        static bool Names(Algorithm value, Algorithm body, object declaration)
            => ReferenceEquals(value, body) || ReferenceEquals(value.Declaration?.Written ?? (object)value, declaration);
    }

    /// <summary>
    /// The structure of a body a deferred region declares. The recorded chain's completed facts were built before the
    /// region's body was loaded, so they know no structure the body declares; a plain body declared there (no transparent
    /// reference, no clause family) is its own structure, declared at <paramref name="level"/>. Null outside a region and
    /// for any other value, which the judgment then leaves to the evaluator.
    /// </summary>
    private (Algorithm Structure, ElaboratedScopeLookup.StaticStructureScope Scope)? MaterializedStructure(
        Algorithm value, ElaboratedPropertyScope level)
        => _inRegion && value is Algorithm.User user
            && ReferenceEquals(ElaboratedScopeLookup.StaticReceiverStructure(user), user)
                ? (user, new ElaboratedScopeLookup.StaticStructureScope(level))
                : null;

    /// <summary>
    /// A DAG-safe scan for a local-only member or a deferred body whose enclosing position must survive materialization.
    /// </summary>
    private sealed class RequiresWalk : AstWalker
    {
        private readonly HashSet<object> _seen = new(ReferenceEqualityComparer.Instance);
        private bool _found;

        protected override bool VisitsExplicitParameterDeclarations => false;
        public override void VisitPattern(Pattern pattern) { }

        internal static bool Holds(Algorithm root, CancellationToken cancellationToken)
        {
            var scan = new RequiresWalk { CancellationToken = cancellationToken };
            scan.VisitAlgorithm(root);
            return scan._found;
        }

        public override void VisitAlgorithm(Algorithm algorithm)
        {
            FrontEndStack.Ensure();
            if (_found || !_seen.Add(algorithm)) return;
            if (algorithm.DeferredRegion is not null) _found = true;
            else base.VisitAlgorithm(algorithm);
        }

        protected override void VisitProperty(Property property)
        {
            if (property.Exposure == PropertyExposure.LocalOnlyCapturedAncestorParameters) _found = true;
            if (!_found) base.VisitProperty(property);
        }

        public override void VisitExpr(Expr expr)
        {
            FrontEndStack.Ensure();
            if (_found || !_seen.Add(expr)) return;
            base.VisitExpr(expr);
        }

        private protected override void VisitCallArguments(OutputBundle arguments)
        {
            if (!_found && _seen.Add(arguments)) base.VisitCallArguments(arguments);
        }
    }
}
