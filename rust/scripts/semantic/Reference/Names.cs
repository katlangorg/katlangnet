// Which declaration each name, member and open target selects, asked where it
// stands in the finished tree. The answers come from the lookup that the editor
// shares with the later passes, not from the recorded decisions of the detector.
// A declaration is its owner and its place in that owner.
using KatLang;

sealed class Names(Graph graph)
{
    /// The parameters that a written name can denote. Forwarding adds others
    /// after them, and those belong to the calls that forwarding wrote.
    sealed class Bindings(bool written) : IOwnedParameterBindings
    {
        public bool DeclaresParameter(ElaboratedPropertyScope level, string name)
        {
            if (level.BranchPattern is { } head && head.BoundNamesExpandingSharedNodesOnce().Contains(name, StringComparer.Ordinal))
                return true;
            return level.OwnerAlgorithm is Algorithm.User body && ParameterPattern.CapturesExpandingSharedNodesOnce(
                written ? body.NameResolutionParameterPatterns : body.ParameterPatterns).Any(c => c.Name == name);
        }
    }

    static readonly Bindings Written = new(true), All = new(false);
    readonly HashSet<Algorithm> bodies = new(ReferenceEqualityComparer.Instance);
    readonly Dictionary<DeferredModuleRegion, (ElaboratedPropertyScope Level, Pattern Head)> clauses =
        new(ReferenceEqualityComparer.Instance);
    List<object> rows = [];
    HostOperations? host;
    Algorithm prelude = null!, math = null!;

    static bool Same(Algorithm a, Algorithm b) => ReferenceEquals(a, b) ||
        a.Declaration is { } x && b.Declaration is { } y && ReferenceEquals(x.Written, y.Written);

    object Owner(Algorithm a)
    {
        if (Same(a, prelude)) return "Prelude";
        if (Same(a, math)) return "Math";
        // An open may point at a native algorithm. A Math member and its
        // lower-case prelude name can denote the same body.
        foreach (var member in math.Properties)
            if (Same(a, member.Value)) return new[] { "Math", member.Name };
        foreach (var member in prelude.Properties)
            if (Same(a, member.Value)) return new[] { "Prelude", member.Name };
        return graph.Written(a);
    }

    object?[] Declared(string kind, object? level, PropertyLookupHit hit)
    {
        var owner = Owner(hit.Owner);
        object? place = hit.Property.Name;
        if (owner is int)
        {
            var i = 0;
            while (!ReferenceEquals(hit.Owner.Properties[i], hit.Property)) i++;
            place = i;
        }
        return level is null ? [kind, owner, place] : [kind, level, owner, place];
    }

    object?[] Selected(ElaboratedPropertyScope scope, string name, Bindings parameters)
    {
        var owned = ElaboratedScopeLookup.SelectOwnedDeclaration(scope, name, parameters);
        if (owned.TryGetParameter(out var binder)) return ["Parameter", Owner(binder.OwnerAlgorithm!)];
        if (owned.TryGetProperty(out _, out var hit)) return Declared("Property", null, hit);
        var opened = ElaboratedScopeLookup.SelectFirstOpenLevel(scope, name);
        if (opened.Level is not { } level) return ["Missing"];
        var at = Owner(level.OwnerAlgorithm!);
        return opened.Single is { } only ? Declared("Opened", at, only.Hit) : ["Ambiguous", at];
    }

    static IEnumerable<Expr> Children(Expr e) => e switch
    {
        Expr.Unary(_, var value) => [value],
        Expr.Binary(_, var left, var right) => [left, right],
        Expr.Comparison(var first, var links) => links.Select(link => link.Operand).Prepend(first),
        Expr.Index(var target, var selectors) => selectors.Prepend(target),
        Expr.SequenceSpread(var child) => [child],
        Expr.Grace(var child, _) => [child],
        Expr.ListLiteral(var items) => items,
        Expr.Capture(var items) => items,
        Expr.Call(var function, var supplied) => supplied.Prepend(function),
        _ => []
    };

    void Expression(Expr e, ElaboratedPropertyScope scope, HashSet<Expr> seen)
    {
        if (!seen.Add(e)) return;
        switch (e)
        {
            case Expr.Resolve(var name): rows.Add(new object[] { "Name", graph.Node(e), Selected(scope, name, Written) }); return;
            case Expr.Param(var name): rows.Add(new object[] { "Name", graph.Node(e), Selected(scope, name, All) }); return;
            case Expr.AlgorithmExpr(var body): Body(body, scope); return;
            case Expr.DotCall(var receiver, var name, var supplied) dot:
                Expression(receiver, scope, seen);
                var known = ElaboratedScopeLookup.CompletedReceiver(receiver, scope);
                rows.Add(new object?[] { "Member", graph.Node(e),
                    known.Kind == StaticStructuralMemberProviderKind.KnownAlgorithm &&
                    ElaboratedScopeLookup.TryLookupProperty(known.Algorithm!, name) is { } hit
                        ? Declared("Property", null, hit) : null });
                // The fallback is a reference only where the member can be missing.
                if (dot.ElaboratedMissSelection?.ToString() is "Always" or "Conditional" && dot.LexicalFallback is { } fallback)
                    Expression(fallback, scope, seen);
                foreach (var item in supplied ?? []) Expression(item, scope, seen);
                return;
            default: foreach (var child in Children(e)) Expression(child, scope, seen); return;
        }
    }

    void Body(Algorithm a, ElaboratedPropertyScope parent, Pattern? head = null,
        CompletedStructureContext? entry = null)
    {
        if (a.DeferredRegion is { } clause)
        {
            if (graph.Joined.TryGetValue(clause, out var joined)) a = joined;
            else clauses[clause] = (parent, head!);
        }
        if (!bodies.Add(a)) return;
        rows.Add(new object[] { "Body", graph.Written(a) });
        // The holder is storage. The rows on its right are written in its parent.
        var scope = a is Algorithm.User { IsAssignmentDeconstructionSource: true }
            ? parent : ElaboratedScopeLookup.CreateScope(a, parent, branchPattern: head, completedContext: entry);
        var seen = new HashSet<Expr>(ReferenceEqualityComparer.Instance);
        foreach (var target in a.Opens)
        {
            var provider = ElaboratedScopeLookup.ResolveOpenProvider(scope, target)?.Target;
            rows.Add(new object?[] { "Open", provider is null ? null : Owner(provider) });
            if (target.OpenTargetHead(out _) is Expr.AlgorithmExpr(var block))
                Body(block, ElaboratedScopeLookup.OpenBlockHeadLevel(scope));
        }
        foreach (var p in a.Properties) Body(p.Value, scope);
        if (a is Algorithm.Conditional family)
            foreach (var branch in family.Branches) Body(branch.Body, scope, branch.Pattern);
        if (a is Algorithm.Alias alias) Expression(alias.Target, scope, seen);
        if (a is Algorithm.User body) foreach (var row in body.Output) Expression(row, scope, seen);
    }

    internal List<object> Read(Algorithm root, HostOperations? operations)
    {
        host = operations;
        return Resolution(root, [], null);
    }

    List<object> Resolution(Algorithm root, IReadOnlyList<(Algorithm Body, Pattern? Pattern)> parents, Pattern? head)
    {
        // A joined body retains its published outer chain. Read the initial
        // tree as a whole even where the pass withheld its publications.
        var entry = head is null ? AnalyzedStaticStructures.ForBoundAst(root, host, declaringScopes: [])
            : AnalyzedStaticStructures.ForBoundAst(root, host);
        var facts = entry.Facts;
        prelude = facts.Prelude;
        math = prelude.Properties.Single(p => p.Name == BuiltinRegistry.MathModuleName).Value;
        var level = ElaboratedScopeLookup.CreateScope(prelude, memberIndexes: new OpenMemberIndexCache(),
            completedContext: facts.Context(facts.PreludeKey));
        foreach (var (body, pattern) in parents)
            level = ElaboratedScopeLookup.CreateScope(body, level, branchPattern: pattern);
        Body(root, level, head, entry);
        return rows;
    }

    /// The names of a body that joined the run, read where its clause stands.
    internal List<object> Read(DeferredModuleRegion region)
    {
        var (level, head) = clauses[region];
        rows = [];
        bodies.Clear();
        var parents = new Stack<(Algorithm, Pattern?)>();
        for (var at = level; at.Parent is not null; at = at.Parent)
            parents.Push((at.OwnerAlgorithm!, at.BranchPattern));
        return Resolution(graph.Joined[region], parents.ToArray(), head);
    }
}
