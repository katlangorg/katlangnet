namespace KatLang;

/// <summary>
/// The front-end half of the <c>open</c> PROVIDER rule: every <c>open</c> target must resolve
/// to an algorithm that needs no call. Runs after parameter-signature completion — the only
/// point at which an INFERRED parameter list is final, so an implicitly parameterized
/// provider (<c>Lib = { public X = 1  p + 1 }</c>, whose output row makes <c>p</c> Lib's
/// own parameter) is refused exactly like an explicit <c>Lib(p)</c> — and before exposure
/// resolution, which it does not depend on. Targets resolve through the shared static
/// resolution (<see cref="ElaboratedScopeLookup.ResolveOpenTarget"/>): a name head by the
/// direct lexical chain, an inline block head (a written <c>{ … }</c> or a loaded module) by
/// itself, and dotted steps through public members; a written target that resolves to nothing,
/// whatever its head, is <see cref="DiagnosticCode.UnresolvedOpenTarget"/>
/// here (a parameter-owned head is parameter detection's <see cref="DiagnosticCode.OpenTargetIsParameter"/>,
/// an illegal target shape — at any depth of its receiver chain — the parser's
/// <see cref="DiagnosticCode.BadOpenForm"/>), so open validity never depends on whether a lookup
/// happens to consult the target.
/// Only the RESOLVED provider is judged — a parameterized head of a dotted target is
/// navigated by identity, and a member of it that captures the head's parameter is the
/// separate accessibility question decided at each access. The evaluator applies the same
/// rule at open resolution (<c>Evaluator.ResolveOpen</c>, Lean <c>resolveOpen</c>), so a tree
/// this pass rejects is never evaluated for a restatement.
/// Scope regions mirror parameter detection: a user algorithm's body is one level, a clause
/// family's own open list (host trees) one level above its branch bodies, and an inline
/// open-target block a separate region starting at the prelude.
/// </summary>
internal sealed class OpenProviderValidator : AstWalker
{
    private readonly DiagnosticBag _diagnostics;
    private readonly Dictionary<ElaboratedPropertyScope, HashSet<object>> _visited = new();
    // Each open TARGET node is reported once, however many regions reach it (by node
    // identity, never by span identity: an imported target has no span).
    private readonly HashSet<Expr> _reported = new(ReferenceEqualityComparer.Instance);
    private readonly OpenPresence _openPresence;
    private ElaboratedPropertyScope _scope;
    private Pattern? _branchPattern;
    private CompletedStructureContext? _enteringCompleted;
    private SharedBodyCensus? _sharedBodies;
    private RegionFreeNames? _regionNames;
    private HashSet<CompletedBodyRegion>? _cleanRegions;
    private readonly BranchBodyVisits _branchBodies = new();
    // Counts the bodies entered (FrontEndTraversalObservations.OpenProviderBodyVisits) and nothing else.
    private FrontEndTraversalObservations? _bodyVisits;
    private readonly Dictionary<StaticScopeKey, HashSet<object>> _completedVisited = new(ReferenceEqualityComparer.Instance);
    // The import site of the module content the walk is inside (see ImportSite): where a
    // refused imported open target — which has no span of its own — is reported. Starts at
    // the site a deferred region recorded for its body.
    private SourceSpan? _importSite;
    // The module units earlier operations of the program completed (a materialized deferred unit only): see VisitAlgorithm.
    private ModuleUnitRegistry? _completedModules;
    // Set while a loading clause's provisional text is judged: a target is reported only when no module of the clause can
    // change its verdict (MOD-10, FixedVerdicts).
    private FixedVerdicts? _fixedVerdicts;

    private OpenProviderValidator(
        DiagnosticBag diagnostics,
        ElaboratedPropertyScope parentScope,
        SourceSpan? importSite,
        FrontEndTraversalObservations? observations,
        OpenPresence? presence = null,
        CancellationToken cancellationToken = default)
    {
        _diagnostics = diagnostics;
        _scope = parentScope;
        _importSite = importSite;
        _openPresence = presence ?? new() { TraversalObservations = observations, CancellationToken = cancellationToken };
        TraversalObservations = observations;
        CancellationToken = cancellationToken;
    }

    protected override bool VisitsExplicitParameterDeclarations => false;

    // SHARED-DAG RULE (AstWalker audit): this walker reads nothing from a clause head — it
    // overrides no binder hook, and a pattern holds no expression or algorithm — so the base
    // per-path head walk is skipped; a host-built head sharing nested groups costs nothing here.
    public override void VisitPattern(Pattern pattern) { }

    private bool FirstVisit(object node)
    {
        if (!_visited.TryGetValue(_scope, out var nodes))
            _visited[_scope] = nodes = new(ReferenceEqualityComparer.Instance);
        return nodes.Add(node);
    }

    /// <summary>Validates every open target of a completed program tree against the prelude-rooted chain.</summary>
    internal static void Validate(
        Algorithm root,
        DiagnosticBag diagnostics,
        HostOperations? hostOperations,
        FrontEndTraversalObservations? observations = null,
        CancellationToken cancellationToken = default)
    {
        // No structural question exists when the DAG contains no opens. Preserve the existing
        // distinct-node presence gate before admitting any contextual lookup graph.
        var presence = new OpenPresence { TraversalObservations = observations, CancellationToken = cancellationToken };
        if (!presence.Contains(root)) return;
        var context = AnalyzedStaticStructures.ForBoundAst(root, hostOperations, cancellationToken: cancellationToken);
        var completed = context.Facts;
        var prelude = completed?.Prelude ?? hostOperations?.SemanticPreludeAlgorithm ?? BuiltinRegistry.SharedSemanticPreludeAlgorithm;
        // The syntax-only presence memo is independent of lookup context. Reuse the scan above
        // rather than silently scanning the same shared bundles again in the validation visitor.
        new OpenProviderValidator(
            diagnostics,
            ElaboratedScopeLookup.CreateScope(prelude, memberIndexes: new OpenMemberIndexCache(observations),
                completedContext: completed?.Context(completed.PreludeKey)),
            importSite: null,
            observations, presence, cancellationToken)
        {
            _sharedBodies = SharedBodyCensus.Of(root, cancellationToken),
            _bodyVisits = observations,
        }.VisitAlgorithm(root);
    }

    /// <summary>
    /// Validates a materialized deferred branch body under the chain recorded at its branch,
    /// starting from the import site the region recorded for the body.
    /// <paramref name="completedModules"/> is the program's module-unit registry: a module an earlier
    /// operation completed is not validated again (see <see cref="VisitAlgorithm"/>).
    /// <paramref name="bodyVisits"/> receives the count of the bodies entered alone; <paramref name="observations"/>
    /// receives every counter of the walk.
    /// </summary>
    internal static void Validate(
        Algorithm root,
        DiagnosticBag diagnostics,
        ElaboratedPropertyScope parentScope,
        SourceSpan? importSite = null,
        FrontEndTraversalObservations? observations = null,
        ModuleUnitRegistry? completedModules = null,
        FrontEndTraversalObservations? bodyVisits = null,
        CancellationToken cancellationToken = default)
        => new OpenProviderValidator(diagnostics, parentScope, importSite, observations,
            new OpenPresence
            {
                TraversalObservations = observations,
                CancellationToken = cancellationToken,
                // The scan that decides where an open remains to be validated does not enter a completed module either.
                CompletedModules = completedModules,
            }, cancellationToken)
        {
            _completedModules = completedModules,
            _bodyVisits = bodyVisits ?? observations,
        }.VisitAlgorithm(root);

    public override void VisitAlgorithm(Algorithm algorithm)
    {
        using var origin = algorithm.IsModuleRoot ? _diagnostics.EnterModule(algorithm) : default;
        // A deferred region's provisional body is validated when it materializes, under the
        // chain recorded at its branch. Before that, the targets no module of the clause can change are judged, by a walk
        // of their own over the clause's provisional text (MOD-10): a clause nested in it is part of it.
        if (algorithm.DeferredRegion is not null && _fixedVerdicts is null)
        {
            if (_openPresence.Contains(algorithm) && algorithm.DeferredRegion.Structure?.WrittenClause is { } written)
            {
                new OpenProviderValidator(_diagnostics, _scope, _importSite, TraversalObservations, _openPresence, CancellationToken)
                {
                    _fixedVerdicts = new FixedVerdicts(_diagnostics, _scope, written, CancellationToken),
                    _completedModules = _completedModules,
                    _branchPattern = _branchPattern,
                }.VisitAlgorithm(algorithm);
            }

            return;
        }

        if (!_openPresence.Contains(algorithm))
            return;

        // ONE MODULE DECLARATION, VALIDATED ONCE PER PROGRAM (Q-32 I-U). A materialized deferred unit RECEIVES every
        // module an earlier error-free operation completed (the parse, or an earlier materialization) as the very
        // declaration that operation elaborated: here, between the unit's resolution and its exposure, its resolved
        // view. That operation judged the module's open targets in the module's own prelude-rooted region, which no
        // holder can change (Q-31 H-P), and reported nothing, or it would have published nothing. So there is nothing
        // to report again, and nothing to walk with: the lookup facts the unit inherits name every body of that
        // module by its CLASSIFIED view (exposure replaced the resolved ones when the operation completed), so a level
        // built over a resolved body of it is bound to no facts. The open targets of the unit that NAME such a module
        // are still judged, at the unit's own levels (ValidateOpens), from those facts.
        if (algorithm.IsModuleRoot && _completedModules?.HasCompleted(algorithm) == true)
            return;

        // A loaded module (Q-31 H-P) is a source unit rooted at the prelude: its opens resolve
        // under the prelude level whatever holds it, so it is validated in that region — once.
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
        // A body several clauses of this level hold is one region, whatever context each reach of it has.
        if (pattern is not null && !_branchBodies.Enter(_scope, algorithm, pattern)) return;
        var completed = CompletedStructureContext.For(algorithm, _scope, pattern);
        // A body of a loading clause's provisional text that holds no completed facts (host-built content that places one
        // body at several places of the clause) has no level to judge a target at: its targets wait for the selection.
        if (completed is null && _fixedVerdicts is not null) return;
        if (completed is not null)
        {
            if (!_completedVisited.TryGetValue(completed.Key, out var nodes))
                _completedVisited[completed.Key] = nodes = new(ReferenceEqualityComparer.Instance);
            if (!nodes.Add(algorithm)) return;
        }
        else if (!FirstVisit(algorithm)) return;
        // A shared body whose free names select what they selected in a context that validated clean validates clean: its opens
        // read the same providers. A body that reported anything is an occurrence's own and is walked again at every reach.
        var region = completed is not null && _sharedBodies?.Holds(algorithm) == true && !algorithm.IsModuleRoot
            ? CompletedBodyRegion.Of(completed.Facts, completed.Key, algorithm, _regionNames ??= new(new NameSetInterner())) : null;
        if (region is not null && _cleanRegions?.Contains(region) == true) return;
        _bodyVisits?.RecordOpenProviderBodyVisit();
        var reported = _diagnostics.ReportedCount;
        var savedCompleted = _enteringCompleted;
        _enteringCompleted = completed;
        try { base.VisitAlgorithm(algorithm); }
        finally { _enteringCompleted = savedCompleted; }
        if (region is not null && _diagnostics.ReportedCount == reported) (_cleanRegions ??= []).Add(region);
    }

    protected override void VisitConditionalBranch(CondBranch branch)
    {
        var saved = _branchPattern;
        _branchPattern = branch.Pattern;
        try { base.VisitConditionalBranch(branch); }
        finally { _branchPattern = saved; }
    }

    protected override void VisitUserAlgorithm(Algorithm.User algorithm)
    {
        var saved = _scope;
        _scope = ElaboratedScopeLookup.CreateScope(algorithm, saved, completedContext: _enteringCompleted);
        try
        {
            ValidateOpens(algorithm.Opens);
            base.VisitUserAlgorithm(algorithm);
        }
        finally
        {
            _scope = saved;
        }
    }

    // A callable alias keeps its own body's opens and declarations (binding indirection): its opens
    // are validated in its own scope exactly like a user body's.
    protected override void VisitAliasAlgorithm(Algorithm.Alias algorithm)
    {
        var saved = _scope;
        _scope = ElaboratedScopeLookup.CreateScope(algorithm, saved, completedContext: _enteringCompleted);
        try
        {
            ValidateOpens(algorithm.Opens);
            base.VisitAliasAlgorithm(algorithm);
        }
        finally
        {
            _scope = saved;
        }
    }

    protected override void VisitConditionalAlgorithm(Algorithm.Conditional algorithm)
    {
        var saved = _scope;
        if (algorithm.Opens.Count > 0)
        {
            _scope = ElaboratedScopeLookup.CreateScope(algorithm, saved, completedContext: _enteringCompleted);
            ValidateOpens(algorithm.Opens);
        }

        try
        {
            base.VisitConditionalAlgorithm(algorithm);
        }
        finally
        {
            _scope = saved;
        }
    }

    protected override void VisitProperty(Property property)
    {
        var saved = _importSite;
        if (ImportSite.OfProperty(property) is { } site)
            _importSite = site;
        try
        {
            // The hoisted RHS is evaluated and elaborated as rows of its written owner.
            // Its storage helper is not a lexical scope or an admitted body context.
            if (property.Value is Algorithm.User { IsAssignmentDeconstructionSource: true } source)
                foreach (var row in source.Output) VisitExpr(row);
            else VisitAlgorithm(property.Value);
        }
        finally { _importSite = saved; }
    }

    // Context matters only where there is an open to validate. A graph-bounded scan
    // prevents the context walk from expanding paths through unrelated shared DAGs.
    private sealed class OpenPresence : AstWalker
    {
        private readonly Dictionary<object, bool> _memo = new(ReferenceEqualityComparer.Instance);
        private bool _found;
        protected override bool VisitsExplicitParameterDeclarations => false;

        // SHARED-DAG RULE (AstWalker audit): this walker reads nothing from a clause head — it
        // overrides no binder hook, and a pattern holds no expression or algorithm — so the base
        // per-path head walk is skipped; a host-built head sharing nested groups costs nothing here.
        public override void VisitPattern(Pattern pattern) { }

        /// <summary>
        /// The module units earlier operations of the program completed (a materialized deferred unit only). The
        /// validator never walks such a module (<see cref="OpenProviderValidator.VisitAlgorithm"/>), so no open inside
        /// it remains to be validated: the scan records it as holding none and does not enter it.
        /// </summary>
        internal ModuleUnitRegistry? CompletedModules { get; init; }

        public bool Contains(Algorithm algorithm)
        {
            VisitAlgorithm(algorithm);
            return _memo[algorithm];
        }

        public override void VisitAlgorithm(Algorithm algorithm)
        {
            if (_memo.TryGetValue(algorithm, out var known)) { _found |= known; return; }
            if (algorithm.IsModuleRoot && CompletedModules?.SkipsValidationOf(algorithm) == true)
            {
                _memo[algorithm] = false;
                return;
            }
            var outer = _found;
            _found = algorithm.Opens.Count > 0;
            base.VisitAlgorithm(algorithm);
            _memo[algorithm] = _found;
            _found |= outer;
        }

        public override void VisitExpr(Expr expression)
        {
            if (_memo.TryGetValue(expression, out var known)) { _found |= known; return; }
            var outer = _found;
            _found = false;
            base.VisitExpr(expression);
            _memo[expression] = _found;
            _found |= outer;
        }

        // A call argument bundle shared by several call nodes (FE-2) is scanned once, like a shared node.
        private protected override void VisitCallArguments(OutputBundle arguments)
        {
            if (_memo.TryGetValue(arguments, out var known)) { _found |= known; return; }
            var outer = _found;
            _found = false;
            base.VisitCallArguments(arguments);
            _memo[arguments] = _found;
            _found |= outer;
        }
    }

    protected override void VisitOpenExpression(Expr expression)
    {
        // An inline open target starts a separate region at the prelude, without the
        // importing owner's declarations (ParameterDetector.ProcessOpenExprs): at the prelude
        // level that carries the facts answering for a block head, which is the chain's root
        // in an eagerly elaborated program. A block of a materialized deferred unit is entered
        // with the unit's own structure, never with its placeholder's bodiless entry in the
        // eager publication, so its own opens are validated like any other body's.
        var saved = _scope;
        _scope = ElaboratedScopeLookup.OpenBlockHeadLevel(_scope);
        try { base.VisitOpenExpression(expression); }
        finally { _scope = saved; }
    }

    public override void VisitExpr(Expr expr)
    {
        // Opens are validated at algorithms only: a subtree that reaches none has nothing to
        // validate in ANY scope region, so it is not walked (FE-3: one argument bundle shared by the
        // owners of K scope regions is not re-walked per region).
        if (!_nestedAlgorithms.Reaches(expr) || !FirstVisit(expr))
            return;

        var saved = _importSite;
        if (expr is Expr.AlgorithmExpr block && ImportSite.OfBlock(block) is { } site)
            _importSite = site;
        try { base.VisitExpr(expr); }
        finally { _importSite = saved; }
    }

    // A call argument bundle shared by several call nodes (FE-2) is visited once per scope region,
    // like a shared node — and not at all when it reaches no algorithm (FE-3).
    private protected override void VisitCallArguments(OutputBundle arguments)
    {
        if (_nestedAlgorithms.Reaches(arguments) && FirstVisit(arguments))
            base.VisitCallArguments(arguments);
    }

    private readonly NestedReachIndex _nestedAlgorithms = new();

    private void ValidateOpens(IReadOnlyList<Expr> opens)
    {
        foreach (var target in opens)
        {
            // Each WRITTEN target is a site the author fixes, so each is reported (a repeated
            // spelling is one provider to lookup, but two places in the source).
            // A target the document wrote is reported at its own span; an imported one at
            // the import site of the module content it lies in. A spanless target with no
            // site (a host-built tree) is left to the evaluator's own open resolution.
            if ((target.Span ?? _importSite) is not { } span)
                continue;

            // The HEAD of a dotted target is checked first: a prelude builtin has no members,
            // so `open count.X` can never provide anything and is refused exactly like the
            // bare `open count` — never left to become an implicit parameter of the opener
            // (the evaluators refuse the same head by kind at open resolution).
            if (DottedHead(target) is { } head
                && ElaboratedScopeLookup.ResolveOpenTarget(_scope, head) is Algorithm.Builtin
                && (_fixedVerdicts is null || _fixedVerdicts.FixesDeclaration(_scope, head, openTarget: true))
                && _reported.Add(target))
            {
                _diagnostics.Add(new Diagnostic(
                    Evaluator.FormatOpenTargetIsBuiltin(Evaluator.OpenExprName(head)),
                    DiagnosticSeverity.Error,
                    span)
                {
                    Code = DiagnosticCode.IllegalInOpen,
                });
                continue;
            }

            if (ElaboratedScopeLookup.ResolveOpenTarget(_scope, target) is not { } provider)
            {
                // `open` is static: a target naming nothing is invalid whether or not any
                // lookup ever consults this level's opens. Left alone, the front end dropped
                // it (its names became implicit parameters) while the evaluator failed as
                // soon as a lookup reached the level (Lean `resolveAllOpens`).
                // In a loading clause's provisional text the facts hold no view of the clause's own
                // declarations: a provider the clause writes is read from its written text (MOD-10).
                if (ElaboratedScopeLookup.DescribeUnresolvedOpenTarget(_scope, target,
                        _fixedVerdicts is null ? null : _fixedVerdicts.WrittenStructure, out var written) is { } reason)
                {
                    if ((_fixedVerdicts is null || _fixedVerdicts.FixesUnresolvedTarget(_scope, target)) && _reported.Add(target))
                    {
                        _diagnostics.Add(new Diagnostic(reason, DiagnosticSeverity.Error, span)
                        {
                            Code = DiagnosticCode.UnresolvedOpenTarget,
                        });
                    }

                    continue;
                }

                if (written is null) continue;
                provider = written;
            }

            // A prelude builtin (`open count`, `open if`) is a callable, never a namespace: the
            // evaluator refuses it by KIND at open resolution (Lean `resolveAlgForOpen`), so the
            // front end refuses it eagerly too — exactly like a provider that declares an input,
            // whose inputs live in its parameter-pattern list where a builtin's live in registry
            // metadata (one top-level pattern is one input, a capture-free `F([])` included).
            var message = provider is Algorithm.Builtin
                ? Evaluator.FormatOpenTargetIsBuiltin(Evaluator.OpenExprName(target))
                : Evaluator.RequiresArguments(provider)
                    ? Evaluator.FormatOpenTargetRequiresArguments(Evaluator.OpenExprName(target), provider, sourceBacked: true)
                    : null;
            if (message is null
                || _fixedVerdicts is not null && !_fixedVerdicts.FixesDeclaration(_scope, target, openTarget: true)
                || !_reported.Add(target))
                continue;

            _diagnostics.Add(new Diagnostic(message, DiagnosticSeverity.Error, span)
            {
                Code = DiagnosticCode.IllegalInOpen,
            });
        }
    }

    /// <summary>The bare name head of a dotted core open form (`open A.B.C` → `A`), or null for any other target.</summary>
    private static Expr? DottedHead(Expr target)
        => target is Expr.DotCall { Args: null } && target.OpenTargetHead() is Expr.Resolve head ? head : null;

}
