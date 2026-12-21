using System.Collections.Immutable;
using BindingSource = KatLang.FixedVerdicts.BindingSource;

namespace KatLang;

/// <summary>
/// Declaration validity over COMPLETED signatures: a property cannot reuse a parameter
/// name from its own or an enclosing lexical algorithm. Lookup in invalid recovery trees
/// is unchanged. Lean: conflictingOwnedNames / validOwnedDeclarations.
/// Callers have already performed the front-end structural preflight.
/// <para><paramref name="programRoot"/> names the ROOT program algorithm when the caller
/// validates a whole program. The root is never called, so its completed signature
/// binds nothing: every root parameter is a name the root itself could not resolve (or
/// a name forwarding lifted into it), and evaluation reports exactly that
/// (<see cref="EvalError.UnresolvedImplicitParams"/>, with the reference and its
/// suggestion). Those phantom inputs are therefore checked only against the root's OWN
/// declarations — where a lifted name meets the property it would have been forwarded
/// from — and never blamed on a declaration nested in a deeper owner: a nested property
/// cannot hide an input no call establishes, and reporting it as the collision would
/// point the user at the wrong declaration (<c>Lib = { public Q = 1 }</c> followed by the
/// root row <c>Q + 1</c> is a missing <c>open Lib</c> / <c>Lib.Q</c>, not a conflict in
/// <c>Lib</c>). A nested owner's completed signature keeps the full rule: its parameters
/// are bound by its calls, so a deeper property of the same name really would hide them.</para>
/// <para>A1 recovery (F4) also runs this rule over the DETECTED tree of a rejected unit
/// (<see cref="ValidateAfterSelfDependentInference"/>); <paramref name="completedSignatures"/>
/// is false there, so no deferred region records those bindings.</para>
/// </summary>
internal sealed class ParameterPropertyCollisionValidator(
    DiagnosticBag diagnostics,
    ParameterPropertyCollisionValidator.ParameterBindings? enclosingParameters = null,
    Algorithm? programRoot = null,
    SourceSpan? importSite = null,
    bool completedSignatures = true) : AstWalker
{
    /// <summary>
    /// The collision rule over the DETECTED tree of a unit that parameter detection rejected with
    /// <see cref="DiagnosticCode.SelfDependentInferredParameters"/> (A1), which never reaches
    /// automatic forwarding. A detected signature holds the written parameters and the inputs Q6
    /// decided Yes; an undecided input is absent, and forwarding only ever appends parameters. So
    /// every collision found here holds whatever the undecided inputs and the forwarding would have
    /// added, and a collision with a parameter only they could supply is not reported. Nothing is
    /// recorded on deferred regions: these bindings are not completed signatures.
    /// </summary>
    internal static void ValidateAfterSelfDependentInference(
        Algorithm detected,
        DiagnosticBag diagnostics,
        ParameterBindings? enclosingParameters,
        Algorithm? programRoot,
        SourceSpan? importSite)
        => new ParameterPropertyCollisionValidator(diagnostics, enclosingParameters, programRoot, importSite, completedSignatures: false)
            .VisitAlgorithm(detected);

    // Validity depends on the names in scope, not the route through a shared DAG. The
    // first conflicting source reach supplies diagnostic metadata for a shared declaration,
    // which is reported once by its declaration NODE (never by span identity: an imported
    // declaration has no span, and a value-type span could not carry identity).
    // A node's visited contexts are CONTEXT IDS: the canonical id of the visible parameter NAME
    // SET (ContextId, a NameSetInterner set), so a visit compares an int — hashing a content key
    // of every name in scope at each node made a P-parameter body O(P²) — and an extension
    // derives its id from the enclosing context's by the names it adds (FE-1), never re-sorting
    // every name in scope. Equal name sets share one id whatever bindings built them, so the
    // memo's equivalence is exactly name-set content, as before. Almost every node is reached in
    // ONE context, so its first context id is stored inline and a set is created only for a node
    // a second distinct context reaches (SEC-S1: a set per visited node was the validator's whole
    // live cost on dense source).
    private readonly Dictionary<object, int> _firstContexts = new(ReferenceEqualityComparer.Instance);
    private Dictionary<object, HashSet<int>>? _visited;
    private readonly Dictionary<ParameterBindings, CanonicalNameSet> _contextNames = new(ReferenceEqualityComparer.Instance);
    private NameSetInterner? _nameSets;
    private readonly HashSet<Property> _reported = new(ReferenceEqualityComparer.Instance);
    // The import site of the module content the walk is inside (see ImportSite): where a
    // conflicting imported declaration — which has no span of its own — is reported. Starts
    // at the site a deferred region recorded for its body.
    private SourceSpan? _importSite = importSite;
    private readonly Dictionary<object, Dictionary<ParameterBindings, ParameterBindings>> _extensions
        = new(ReferenceEqualityComparer.Instance);
    private readonly Dictionary<Pattern, IReadOnlyList<ParameterDeclaration>> _binders = new(ReferenceEqualityComparer.Instance);
    private ParameterBindings _parameters = enclosingParameters ?? ParameterBindings.Empty;

    /// <summary>
    /// Immutable completed bindings retained across deferred materialization: each visible
    /// parameter name with its first declaration's span, nearest signature winning. PERSISTENT
    /// (FE-1): an extension shares the enclosing entries and writes only its own names. A wide
    /// shared implicit-signature template extends by ONE layer whose names answer with the
    /// template's first declaration of each name (FE-3), so owners sharing an L-wide signature do
    /// not write L entries each; a lookup consults the entries written since the nearest layer,
    /// then each layer outward.
    /// </summary>
    internal sealed class ParameterBindings
    {
        /// <summary>
        /// The smallest template that extends by a LAYER; a narrower one is written as entries (a few
        /// writes are cheaper than a layer every later lookup must consult).
        /// </summary>
        internal const int TemplateLayerMinimum = 8;

        internal static readonly ParameterBindings Empty = new(
            ImmutableDictionary.Create<string, (SourceSpan? Span, BindingSource Source)>(StringComparer.Ordinal), below: null, template: null);

        private ParameterBindings(
            ImmutableDictionary<string, (SourceSpan? Span, BindingSource Source)> entries,
            ParameterBindings? below,
            ImplicitSignatureTemplate? template,
            BindingSource templateSource = BindingSource.Inferred)
        {
            Entries = entries;
            Below = below;
            Template = template;
            TemplateSource = templateSource;
        }

        /// <summary>The entries written since the nearest template layer beneath (empty for a layer).</summary>
        internal ImmutableDictionary<string, (SourceSpan? Span, BindingSource Source)> Entries { get; }

        /// <summary>The nearest template layer beneath these entries (for a layer: what it extended).</summary>
        internal ParameterBindings? Below { get; }

        /// <summary>The template this layer adds (FE-3), or null for an entry segment.</summary>
        internal ImplicitSignatureTemplate? Template { get; }
        private BindingSource TemplateSource { get; }

        internal bool IsEmpty => Template is null && Entries.Count == 0 && Below is null;

        /// <summary>Every visible declaration, nearest binding per name, as a read-only view over the layers.</summary>
        internal IReadOnlyDictionary<string, SourceSpan?> Declarations => new DeclarationView(this);

        private sealed class DeclarationView(ParameterBindings bindings) : IReadOnlyDictionary<string, SourceSpan?>
        {
            public SourceSpan? this[string key]
                => bindings.TryGetDeclaration(key, out var span) ? span : throw new KeyNotFoundException(key);

            public IEnumerable<string> Keys => bindings.Names;

            public IEnumerable<SourceSpan?> Values => Keys.Select(key => this[key]);

            public int Count => bindings.Names.Count();

            public bool ContainsKey(string key) => bindings.TryGetDeclaration(key, out _);

            public bool TryGetValue(string key, out SourceSpan? value) => bindings.TryGetDeclaration(key, out value);

            public IEnumerator<KeyValuePair<string, SourceSpan?>> GetEnumerator()
            {
                foreach (var key in Keys)
                    yield return new(key, this[key]);
            }

            System.Collections.IEnumerator System.Collections.IEnumerable.GetEnumerator() => GetEnumerator();
        }

        /// <summary>The nearest visible declaration of <paramref name="name"/>, with its span.</summary>
        internal bool TryGetDeclaration(string name, out SourceSpan? span) => TryGetDeclaration(name, out span, out _);

        internal bool TryGetDeclaration(string name, out SourceSpan? span, out BindingSource source)
        {
            source = BindingSource.Inferred;
            for (var node = this; node is not null; node = node.Below)
            {
                if (node.Template is { } template)
                {
                    if (template.Facts.TryGetFirstCapture(name, out var capture))
                    {
                        span = capture.Span;
                        source = node.TemplateSource;
                        return true;
                    }
                }
                else if (node.Entries.TryGetValue(name, out var declaration))
                {
                    (span, source) = declaration;
                    return true;
                }
            }

            span = null;
            return false;
        }

        /// <summary>Every visible name, nearest binding first (canonicalization of a context this validator did not build).</summary>
        internal IEnumerable<string> Names
        {
            get
            {
                var seen = new HashSet<string>(StringComparer.Ordinal);
                for (var node = this; node is not null; node = node.Below)
                {
                    IEnumerable<string> names = node.Template is { } template ? template.Facts.NameSet : node.Entries.Keys;
                    foreach (var name in names)
                    {
                        if (seen.Add(name))
                            yield return name;
                    }
                }
            }
        }

        /// <summary>These bindings with <paramref name="entries"/> written over them (a new entry segment above a layer).</summary>
        internal ParameterBindings WithEntries(ImmutableDictionary<string, (SourceSpan? Span, BindingSource Source)> entries)
            => new(entries, Template is null ? Below : this, template: null);

        /// <summary>A builder over the entry segment an extension of these bindings writes into.</summary>
        internal ImmutableDictionary<string, (SourceSpan? Span, BindingSource Source)>.Builder EntryBuilder()
            => Template is null ? Entries.ToBuilder() : Empty.Entries.ToBuilder();

        /// <summary>These bindings with every name of <paramref name="template"/> added as one layer.</summary>
        internal ParameterBindings WithTemplateLayer(ImplicitSignatureTemplate template, BindingSource source)
            => new(Empty.Entries, this, template, source);
    }

    protected override bool VisitsExplicitParameterDeclarations => false;

    private NameSetInterner NameSets => _nameSets ??= new NameSetInterner(TraversalObservations);

    private bool FirstVisit(object node)
    {
        var context = ContextId(_parameters);
        if (!_firstContexts.TryGetValue(node, out var first))
        {
            _firstContexts.Add(node, context);
            return true;
        }

        if (first == context)
            return false;
        var visited = _visited ??= new(ReferenceEqualityComparer.Instance);
        if (!visited.TryGetValue(node, out var contexts))
            visited.Add(node, contexts = [first]);
        return contexts.Add(context);
    }

    // Equal name sets share one id, so the memo's equivalence is exactly name-set equality.
    private int ContextId(ParameterBindings bindings) => ContextNames(bindings).Id;

    // A context this validator extended already has its set (see Extend); one it did not build —
    // the empty context or a deferred region's recorded enclosing bindings — is canonicalized once.
    private CanonicalNameSet ContextNames(ParameterBindings bindings)
    {
        if (_contextNames.TryGetValue(bindings, out var names))
            return names;
        TraversalObservations?.RecordCollisionContextIntern();
        names = NameSets.With(NameSetInterner.Empty, bindings.Names);
        _contextNames.Add(bindings, names);
        return names;
    }

    /// <summary>
    /// The module units earlier operations of the program completed (a materialized deferred unit only): a module one
    /// of them carried through its whole pipeline was judged there, in the empty context every holder gives it, and is
    /// not walked again (see <see cref="VisitAlgorithm"/>).
    /// </summary>
    internal ModuleUnitRegistry? CompletedModules { get; init; }

    public override void VisitAlgorithm(Algorithm algorithm)
    {
        using var origin = algorithm.IsModuleRoot ? diagnostics.EnterModule(algorithm) : default;
        // ONE MODULE DECLARATION, VALIDATED ONCE PER PROGRAM (Q-32 I-U). A materialized deferred unit receives every
        // module an earlier error-free operation completed as the very declaration that operation elaborated. A
        // module meets none of its holder's parameters, so that operation judged it exactly as this walk would, and
        // reported nothing, or it would have published nothing: there is nothing to report again and nothing to
        // record (a placeholder inside it already carries the bindings that operation recorded).
        if (algorithm.IsModuleRoot && CompletedModules?.SkipsValidationOf(algorithm) == true)
            return;

        // A loaded module (Q-31 H-P) is a source unit rooted at the prelude: it meets none of its
        // holder's parameters, so it is validated in the empty context — once, wherever it is held.
        if (algorithm.IsModuleRoot && !_parameters.IsEmpty)
        {
            var holder = _parameters;
            _parameters = ParameterBindings.Empty;
            try { VisitAlgorithm(algorithm); }
            finally { _parameters = holder; }
            return;
        }

        if (!FirstVisit(algorithm))
            return;
        // Provisional deferred signatures are not declarations of the loaded program.
        // Record completed ancestors and branch binders on the region the placeholder
        // carries; validate after materialization. (This walk rewrites nothing, so the
        // recording is the one in-place update a region ever receives from the front end.)
        if (algorithm.DeferredRegion is { } region && !_beforeSelection)
        {
            if (completedSignatures)
            {
                region.RecordValidation(_parameters);
                // Keep the nearest parameter declarations, but isolate provisional visits from completed
                // ones. A shared node visited here must still be validated in a non-deferred occurrence.
                if (region.Structure?.WrittenClause is { } written)
                    new ParameterPropertyCollisionValidator(diagnostics, _parameters, programRoot: null, _importSite)
                    {
                        TraversalObservations = TraversalObservations,
                        CancellationToken = CancellationToken,
                        _beforeSelection = true,
                        _fixedVerdicts = new FixedVerdicts(diagnostics, family: null, written, CancellationToken),
                        _branchBody = algorithm,
                    }.VisitAlgorithm(algorithm);
            }
        }
        else
            base.VisitAlgorithm(algorithm);
    }

    public override void VisitExpr(Expr expr)
    {
        // Validity is decided only at algorithms: a subtree that reaches none has nothing to
        // validate in ANY context, so it is not walked (FE-3: one argument bundle shared by K
        // owners — K visible-parameter contexts — is not re-walked per owner).
        if (!_nestedAlgorithms.Reaches(expr) || !FirstVisit(expr))
            return;
        var saved = _importSite;
        if (expr is Expr.AlgorithmExpr block && ImportSite.OfBlock(block) is { } site)
            _importSite = site;
        try { base.VisitExpr(expr); }
        finally { _importSite = saved; }
    }

    // A call argument bundle shared by several call nodes (FE-2) is visited once per context,
    // like a shared node.
    private protected override void VisitCallArguments(OutputBundle arguments)
    {
        if (_nestedAlgorithms.Reaches(arguments) && FirstVisit(arguments))
            base.VisitCallArguments(arguments);
    }

    private readonly NestedReachIndex _nestedAlgorithms = new();

    protected override void VisitProperty(Property property)
    {
        var saved = _importSite;
        if (ImportSite.OfProperty(property) is { } site)
            _importSite = site;
        try { VisitAlgorithm(property.Value); }
        finally { _importSite = saved; }
    }

    protected override void VisitOpenExpression(Expr expr)
    {
        // Match ParameterDetector.ProcessOpenExprs: an inline open target starts a
        // separate owner region at the prelude, without the importing owner's inputs.
        var saved = _parameters;
        _parameters = ParameterBindings.Empty;
        try { base.VisitOpenExpression(expr); }
        finally { _parameters = saved; }
    }

    protected override void VisitUserAlgorithm(Algorithm.User algorithm)
    {
        var saved = _parameters;
        var source = FixedVerdicts.ParametersOf(algorithm);
        if (_beforeSelection)
        {
            // The bodies from the clause's down to this one: a branch body and a written list infer nothing. An inferred
            // list no module of the clause can change binds like a written one (MOD-10, FixedVerdicts.FixesList).
            _chain.Add((algorithm, ReferenceEquals(algorithm, _branchBody) || source != BindingSource.Inferred));
            if (source == BindingSource.Inferred && _fixedVerdicts!.FixesChain(_chain))
                source = BindingSource.FixedInferred;
        }
        else if (completedSignatures && source == BindingSource.Inferred)
        {
            // These are the completed owners RecordValidation carries into the next pending unit.
            // Inside that unit only FixesChain can establish the same fact, even under a nested clause.
            source = BindingSource.FixedInferred;
        }

        _parameters = Extend(algorithm.ParameterPatterns, source);
        try
        {
            if (!_parameters.IsEmpty)
                ReportOwner(algorithm);
            // The root program's phantom signature is checked against its own declarations
            // only (see the class documentation): nested owners descend without it.
            if (ReferenceEquals(algorithm, programRoot))
                _parameters = saved;
            base.VisitUserAlgorithm(algorithm);
        }
        finally
        {
            _parameters = saved;
            if (_beforeSelection) _chain.RemoveAt(_chain.Count - 1);
        }
    }

    // A callable alias declares no parameters (binding indirection), but its own body's properties
    // still meet the parameters of the enclosing algorithms.
    protected override void VisitAliasAlgorithm(Algorithm.Alias algorithm)
    {
        if (!_parameters.IsEmpty)
            ReportOwner(algorithm);
        // An alias is a level of the clause too: what it declares below meets its opens.
        if (_beforeSelection) _chain.Add((algorithm, true));
        try { base.VisitAliasAlgorithm(algorithm); }
        finally
        {
            if (_beforeSelection) _chain.RemoveAt(_chain.Count - 1);
        }
    }

    protected override void VisitConditionalBranch(CondBranch branch)
    {
        if (!_binders.TryGetValue(branch.Pattern, out var parameters))
        {
            // First declaration wins (Extend): a structural node shared along several paths of a
            // host-built head is expanded once (SHARED-DAG RULE), so the binders keep their
            // first-occurrence order and the walk is linear in the head's distinct nodes. For a
            // tree no node is met twice and the list is the per-occurrence one.
            var declarations = new List<ParameterDeclaration>();
            var pending = new Stack<Pattern>();
            HashSet<Pattern>? expanded = null;
            pending.Push(branch.Pattern);
            while (pending.TryPop(out var current))
            {
                switch (current)
                {
                    case Pattern.Bind binder:
                        declarations.Add(new(binder.Name, binder.NameSpan));
                        break;
                    case Pattern.SequenceValue group:
                        if (!(expanded ??= new(ReferenceEqualityComparer.Instance)).Add(group))
                            break;
                        for (var i = group.Items.Count - 1; i >= 0; i--)
                            pending.Push(group.Items[i]);
                        break;
                    case Pattern.ListValue list:
                        if (!(expanded ??= new(ReferenceEqualityComparer.Instance)).Add(list))
                            break;
                        for (var i = list.Items.Count - 1; i >= 0; i--)
                            pending.Push(list.Items[i]);
                        break;
                    case Pattern.LitInt or Pattern.LitString or Pattern.LitBool:
                        break;
                    default:
                        throw new InvalidOperationException($"Unhandled pattern: {current.GetType().Name}");
                }
            }
            _binders.Add(branch.Pattern, parameters = declarations);
        }
        var saved = _parameters;
        var savedBranchBody = _branchBody;
        _parameters = Extend(parameters);
        // A branch body is closed: its binders are the complete input of the branch (FixedVerdicts.FixesList).
        if (_beforeSelection) _branchBody = branch.Body;
        try { VisitAlgorithm(branch.Body); }
        finally
        {
            _parameters = saved;
            _branchBody = savedBranchBody;
        }
    }

    private ParameterBindings Extend(IReadOnlyList<ParameterPattern> parameterPatterns, BindingSource source)
    {
        if (parameterPatterns.Count == 0)
            return _parameters;

        // A shared implicit-signature template (FE-3): its shared tail extends the context by ONE
        // layer — once per enclosing context, however many owners share it — and a composed
        // signature's owner-local head by entries above that layer (disjoint names, so the order of
        // the two writes cannot change a first-declaration span).
        // A shared layer carries its owner's source just like the entries above it.
        if (parameterPatterns is ImplicitSignatureTemplate template
            && (template.Tail ?? template).Facts.CaptureCount >= ParameterBindings.TemplateLayerMinimum)
        {
            var layered = ExtendByLayer(_parameters, template.Tail ?? template, source);
            return template.IsComposed
                ? Extend(layered, template, source, static composed => ParameterPattern.CapturesExpandingSharedNodesOnce(composed.Head))
                : layered;
        }

        // First declaration wins (Extend), so a name list in first-occurrence order is all that is
        // read: shared host pattern nodes are expanded once (SHARED-DAG RULE), for a tree exactly
        // the flatten.
        return Extend(_parameters, parameterPatterns, source, static patterns => ParameterPattern.CapturesExpandingSharedNodesOnce(patterns));
    }

    private ParameterBindings Extend(IReadOnlyList<ParameterDeclaration> parameters)
        => parameters.Count == 0 ? _parameters : Extend(_parameters, parameters, BindingSource.BranchPattern, static declarations => declarations);

    // Keyed by the STORED list instance: a user algorithm's pattern list (the one parameter
    // channel; its flat Parameters view is a fresh projection per read, so it can never be the
    // memo key) or a branch pattern's binder list. Deconstruction helpers can share one wide
    // pattern list. Extend it once per enclosing context, rather than flatten and scan N
    // declarations for each of N helpers.
    private ParameterBindings Extend<TList>(
        ParameterBindings context,
        TList signature,
        BindingSource source,
        Func<TList, IReadOnlyList<ParameterDeclaration>> declarationsOf)
        where TList : class
    {
        // One owner's list can be fixed where another's of the same shared list is not: each source has its memo.
        var extensions = source == BindingSource.FixedInferred ? _fixedExtensions : _extensions;
        if (!extensions.TryGetValue(signature, out var contexts))
            extensions.Add(signature, contexts = new(ReferenceEqualityComparer.Instance));
        if (contexts.TryGetValue(context, out var extended))
            return extended;
        // PERSISTENT extension (FE-1): the enclosing declarations are shared, never copied, and
        // the context's name set is the enclosing one's extended by this signature's names.
        // First declaration wins within one signature; a nearer signature wins over
        // ancestors. Repeated pattern names therefore retain their first source anchor.
        var declarations = context.EntryBuilder();
        var parameters = declarationsOf(signature);
        for (var i = parameters.Count - 1; i >= 0; i--)
        {
            declarations[parameters[i].Name] = (parameters[i].Span, source);
            TraversalObservations?.RecordContextEntryWritten();
        }
        extended = context.WithEntries(declarations.ToImmutable());
        var enclosingNames = ContextNames(context);
        TraversalObservations?.RecordCollisionContextIntern();
        _contextNames.Add(extended, NameSets.With(enclosingNames, parameters.Select(static parameter => parameter.Name)));
        contexts.Add(context, extended);
        return extended;
    }

    // One layer per (template, enclosing context): the template's names are canonicalized once per
    // validator and combined with the enclosing context's set by the interner's memoized union.
    private ParameterBindings ExtendByLayer(ParameterBindings context, ImplicitSignatureTemplate template, BindingSource source)
    {
        var extensions = source == BindingSource.FixedInferred ? _fixedExtensions : _extensions;
        if (!extensions.TryGetValue(template, out var contexts))
            extensions.Add(template, contexts = new(ReferenceEqualityComparer.Instance));
        if (contexts.TryGetValue(context, out var extended))
            return extended;
        extended = context.WithTemplateLayer(template, source);
        TraversalObservations?.RecordContextTemplateLayer();
        TraversalObservations?.RecordCollisionContextIntern();
        if (!_templateNames.TryGetValue(template, out var templateNames))
            _templateNames.Add(template, templateNames = NameSets.With(NameSetInterner.Empty, template.Facts.Names));
        _contextNames.Add(extended, NameSets.Union(ContextNames(context), templateNames));
        contexts.Add(context, extended);
        return extended;
    }

    private readonly Dictionary<ImplicitSignatureTemplate, CanonicalNameSet> _templateNames = new(ReferenceEqualityComparer.Instance);

    // True only while walking a loading clause in the initial reporting walk.
    private bool _beforeSelection;

    // The initial reporting walk of a loading clause (MOD-10): the clause's facts, the bodies from the clause's body down to
    // the one walked (each with whether it is closed), and the branch body about to be walked, which infers nothing.
    private FixedVerdicts? _fixedVerdicts;
    private readonly List<(Algorithm Body, bool Closed)> _chain = [];
    private Algorithm? _branchBody;
    private readonly Dictionary<object, Dictionary<ParameterBindings, ParameterBindings>> _fixedExtensions
        = new(ReferenceEqualityComparer.Instance);

    private void ReportOwner(Algorithm owner)
    {
        foreach (var property in owner.Properties)
        {
            if (!_parameters.TryGetDeclaration(property.Name, out var parameterSpan, out var source)
                || _beforeSelection && !FixedVerdicts.Fixes(source))
                continue;
            if (!_reported.Add(property))
                continue;
            // The parameter's position is stated only when the document wrote it (an imported
            // parameter has none, and a module-relative coordinate is never rendered).
            var location = parameterSpan is { } declared
                ? $" The parameter is declared at line {declared.Start.Line}, column {declared.Start.Column}."
                : "";
            var message =
                $"Property '{property.Name}' conflicts with parameter '{property.Name}' in the same or an enclosing algorithm. Rename one of the declarations.{location}";
            // A written declaration is reported at each of its name occurrences (a clause
            // family contributes several); an imported one — no occurrence spans — once, at
            // the import site. A document-owned synthetic declaration (no spans, no site)
            // cannot conflict: its name is not an identifier a parameter can carry.
            if (property.DeclarationSpans.Count > 0)
            {
                foreach (var span in property.DeclarationSpans)
                    diagnostics.Add(CreateCollisionDiagnostic(message, span));
            }
            else if (_importSite is { } site)
            {
                diagnostics.Add(CreateCollisionDiagnostic(message, site));
            }
        }
    }

    private static Diagnostic CreateCollisionDiagnostic(string message, SourceSpan span)
        => new(message, DiagnosticSeverity.Error, span) { Code = DiagnosticCode.ParameterPropertyCollision };
}
