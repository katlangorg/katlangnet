using System.Globalization;
using System.Numerics;
using System.Text;
using KatLang.Evaluation.Caching;

namespace KatLang.Tests;

/// <summary>
/// Prints an elaborated C# AST in the Lean constructor syntax used by the
/// generated differential artifacts <c>lean/SemanticExplorerCases.lean</c> and
/// <c>lean/LanguageSpecCases.lean</c>.
///
/// <para>
/// Track 9 found a corpus-fidelity defect where a hand-written Lean program
/// declared <c>publicProp "X"</c> for source that actually elaborates <c>X</c>
/// as PRIVATE, so 109 differential cases compared structurally different
/// programs. This encoder exists so a differential case's Lean program can be
/// PRODUCED from the source's real elaborated AST instead of transcribed by
/// eye: both corpora now derive every Lean-representable case's program
/// through <see cref="EncodeProgram"/> (see <c>SemanticExplorerCorpus</c> and
/// <c>LanguageSpecCorpus</c>), and <c>OpenVisibilityCorpusFidelityTests</c> +
/// <c>LeanAstEncoderTests</c> pin the encoding itself against manually
/// reviewed golden text.
/// </para>
///
/// <para>
/// Coverage is deliberately bounded to the Lean-modeled elaborated surface:
/// anything else throws rather than printing something plausible but wrong —
/// an encoder that silently approximated would reintroduce the very defect it
/// guards against. The deliberate exclusions are <see cref="Expr.Grace"/>
/// (front-end elaboration consumes and strips it, so no elaborated tree
/// contains one), <see cref="Expr.NativeCall"/> (it exists only inside
/// prelude/host wrapper bodies, never inside a source program's AST; the Lean
/// core deliberately does not model natives), and
/// <see cref="Algorithm.Builtin"/> (a prelude member, likewise never part of
/// a source program) — with ONE deliberate inclusion: the INLINE <c>tick</c>
/// builtin of a host-built tree (<see cref="EncodeBuiltin"/>), the only way a body
/// under a raw host chain, which has no prelude level, can call the run's
/// counter. Numbers must be integer-valued AND render as plain integers
/// (the Lean core is <c>Int</c>; the runtime keeps Decimal128 quantum, so
/// <c>1.0</c> is refused) and strings must be control-character-free; both are
/// validated fail-loud. In an alias's written target and its own <c>open</c>
/// targets a number must moreover be stored in the representation its digits
/// parse to, because FWD-03 compares stored representations there, and so must
/// a literal in a clause family's branch patterns or the output rows of distinct
/// copies of one declaration. The one declaration rule compares these by representation (see
/// <c>RequireParsedLiteralRepresentations</c> and <c>RequireParsedPatternRepresentations</c>).
/// </para>
///
/// <para>
/// HOST-DIFF-1: a host-built AST may carry PRE-WIRED parent scopes
/// (<see cref="Algorithm.User.Parent"/>, <see cref="Algorithm.Conditional.Parent"/>,
/// <see cref="Algorithm.Alias.Parent"/>, each a finite <see cref="ScopeCtx"/> chain). Such an
/// algorithm encodes as <c>Algorithm.withParent (some scope) …</c> over its ordinary encoding, the
/// scope as the ownerless <c>ScopeCtx.mk</c> level it is (see <c>EncodeScope</c>), inner to outer;
/// an unwired algorithm keeps its exact former text. The sharing pre-pass walks parent scopes too,
/// and shared properties keep declaration provenance separately from their declaring scope.
/// HOST-LEAN-O6: every host level also carries its OBJECT's host-scope token in its identity slot
/// (<c>PropertyIdentity.host</c>, one per <see cref="ScopeCtx"/> object by reference, see
/// <c>HostToken</c>), so C#'s by-reference identity of ownerless levels — at the declaring level
/// and at every ancestor, empty and opens-only levels included — is an explicit input of the
/// Lean cache owner, alias cell, callable, open-provider and accessibility identities. Lean
/// cannot rediscover object identity from equal values; this reference map is the encoder's half
/// of the host-token contract, and Lean's <c>hostTokenViolation?</c> checks the
/// consistency half. The deliberate boundaries: evaluator-created scopes (internal
/// owner/activation state) are refused, and a cyclic or over-deep graph is refused by the
/// evaluator's own structural preflight.
/// </para>
///
/// <para>
/// THE MODELED DOMAIN (<see cref="LeanEncodingDomain"/>). Every entry point that takes a tree —
/// <see cref="EncodeProgram"/>, <see cref="EncodeAlgorithm"/>, <see cref="EncodeExpr"/> and
/// <see cref="EncodeProperty"/> — encodes Lean EVALUATOR EVIDENCE by default, the text every
/// differential corpus and Lean guard module is built from: besides every refusal above, the
/// evaluator's admission walk must report no deferred module region anywhere in the graph
/// (<c>AdmittedProgramFacts.HasDeferredModuleRegion</c>, the fact a run decides from the same walk:
/// the root, any depth below it, and host-wired parent scopes alike). A placeholder's body is a
/// provisional elaboration that evaluation replaces when it selects the branch, and Lean's input
/// model has no deferred regions, so printing it would yield a plausible but different program. Only
/// an explicit <see cref="LeanEncodingDomain.SyntaxOnly"/> encoding — structural text compared with
/// another tree's or printed for a diagnosis, never handed to Lean — prints a placeholder's
/// provisional body; for every other tree the two domains print identical text.
/// <see cref="EncodePattern"/> and <see cref="QuoteString"/> take no algorithm, so no deferred region
/// can reach them.
/// </para>
/// </summary>
public static class LeanAstEncoder
{
    public static string EncodeProgram(Algorithm root, LeanEncodingDomain domain = LeanEncodingDomain.EvaluatorEvidence)
    {
        var encoding = new LeanAstEncoding(root, domain);
        return encoding.Complete(encoding.EncodeProgram(root));
    }
    /// <summary>
    /// A Lean Boolean comparing exposure on the elaborated structure. Literal payloads are opaque to
    /// this judgment. Keep the numeric and string node kinds, encoding a Decimal128 by all its bits
    /// and a string by its UTF-16 code units. Only this entry uses that representation, and only the
    /// comparison is returned. The evaluator encoder keeps its own exact-value admission rules.
    /// </summary>
    internal static string EncodeExposureAgreement(Algorithm root, string prelude)
    {
        var encoding = new LeanAstEncoding(root, LeanEncodingDomain.EvaluatorEvidence, exposureLiterals: true);
        return $"exposureAgrees ({encoding.Complete(encoding.EncodeProgram(root))}) {prelude}";
    }

    /// <summary>A static compilation unit as seen by the eager family. Pending module namespaces
    /// are empty at this stage. This typed term cannot serve as a Lean evaluator program.</summary>
    internal static string EncodeProvisionalExposureUnit(Algorithm root)
    {
        var encoding = new LeanAstEncoding(root, LeanEncodingDomain.EvaluatorEvidence, exposureLiterals: true, provisional: true);
        return $"ExposureUnit.program ({encoding.Complete(encoding.EncodeProgram(root))})";
    }

    // The Lean prelude already supplies the builtins. The signature-only Math namespace, its
    // aliases and any host wrappers come from the same semantic prelude as the parsed program.
    internal static string EncodeExposurePrelude(Algorithm.User prelude)
        => "[" + string.Join(", ", prelude.Properties.Where(p => p.Value is not Algorithm.Builtin)
            .Select(p => EncodeProperty(p))) + "]";

    public static string EncodeAlgorithm(Algorithm algorithm, LeanEncodingDomain domain = LeanEncodingDomain.EvaluatorEvidence)
    {
        var encoding = new LeanAstEncoding(algorithm, domain);
        return encoding.Complete(encoding.EncodeAlgorithm(algorithm));
    }
    public static string EncodeExpr(Expr expression, LeanEncodingDomain domain = LeanEncodingDomain.EvaluatorEvidence)
    {
        var encoding = new LeanAstEncoding(expression, domain);
        return encoding.Complete(encoding.EncodeExpr(expression));
    }
    public static string EncodeProperty(Property property, LeanEncodingDomain domain = LeanEncodingDomain.EvaluatorEvidence)
    {
        var encoding = new LeanAstEncoding(property.Value, domain);
        return encoding.Complete(encoding.EncodeProperty(property));
    }
    public static string EncodePattern(Pattern pattern) => LeanAstEncoding.EncodePattern(pattern);

    /// <summary>
    /// The Lean term of an elaborated root's ROOT ROW INPUTS (Q-42; Lean <c>RootRowInputs</c>): one
    /// list per written output row, holding the inferred root inputs that row requires in the
    /// root's signature order — or <c>null</c> when the root carries none (every host-built tree,
    /// every root that accepts an empty supply, and a root none of whose output rows requires an
    /// input), for which the Lean run takes its default <c>[]</c>. The facts are an INPUT of the
    /// Lean model like a property's exposure, so they are read from the very root whose program
    /// <see cref="EncodeProgram"/> prints and never recomputed here: a Lean guard that RUNS a
    /// program must pass them (<see cref="RunReference"/>), or Lean would report the whole-root
    /// failure where C# stops at the first requiring row.
    /// </summary>
    public static string? EncodeRootRowInputs(Algorithm root)
    {
        if (root is not Algorithm.User { RootRowInputs: { } inputs })
            return null;

        var rows = new string[inputs.RowCount];
        for (var row = 0; row < rows.Length; row++)
            rows[row] = "[" + string.Join(", ", inputs.NamesOf(row).Select(LeanAstEncoding.Quote)) + "]";
        return "[" + string.Join(", ", rows) + "]";
    }

    /// <summary>
    /// How a guard that RUNS the program defined as <paramref name="name"/> refers to it: the name
    /// itself, or — for a root that carries root-row inputs (<see cref="EncodeRootRowInputs"/>) —
    /// the name with those facts, <c>(withRootRows name facts)</c>. The definition stays a plain
    /// <c>Expr</c>, which other artifacts read by name; the shared observation helpers
    /// (<see cref="LeanObsTemplate.SharedDefinitions"/>) take a <c>ProgramCase</c>, to which a bare
    /// <c>Expr</c> coerces with no facts.
    /// </summary>
    public static string RunReference(string name, string? rootRows)
        => rootRows is null ? name : $"(withRootRows {name} {rootRows})";

    /// <summary>
    /// A Lean string literal with exactly <paramref name="value"/>'s text (the encoder's own
    /// spelling): how a generated <c>#guard</c> embeds an expected neutral observation, so a
    /// string result holding a quote, a backslash, a line feed or a tab stays faithful.
    /// </summary>
    public static string QuoteString(string value) => LeanAstEncoding.Quote(value);
}

/// <summary>
/// What a <see cref="LeanAstEncoder"/> text is for, which decides the trees the encoder admits.
/// </summary>
public enum LeanEncodingDomain
{
    /// <summary>
    /// LEAN EVALUATOR EVIDENCE, the default: a program a Lean guard evaluates or a definition a Lean
    /// guard reads, so the tree must lie in the modeled domain. Besides every other refusal of the
    /// encoder, a tree whose admitted graph holds a deferred module region is refused
    /// (<see cref="LeanAstEncoding.DeferredRegionRefusal"/>).
    /// </summary>
    EvaluatorEvidence,

    /// <summary>
    /// SYNTAX-ONLY or DIAGNOSTIC text that never reaches Lean: the span-free structure of a tree
    /// compared with another tree's, or printed for a diagnosis. A deferred module region's
    /// placeholder prints its provisional body; every other refusal of the encoder stays. Never use
    /// it to build a Lean program, definition or guard.
    /// </summary>
    SyntaxOnly,
}

internal sealed class LeanAstEncoding
{
    private readonly SharedDeclarations _sharing = new();
    // Keyed by the C# owner identity, so an ownerless host ANCESTOR of the owner counts by object
    // reference (HOST-NESTED-1): owned declarations under two distinct host objects get distinct ids.
    private readonly Dictionary<StructuralOwnerIdentity, Dictionary<Property, int>> _identities = new();
    // HOST-LEAN-O6: the Lean host-scope token (`PropertyIdentity.host`) of every ORIGINAL host-built
    // ScopeCtx object, by reference: one object reached through any number of edges is one token,
    // and distinct objects — record copies, levels sharing a property list, empty and opens-only
    // levels included — are distinct tokens. One map per encoding, so one compared graph has one
    // token namespace. Evaluator-owned traversal scopes (`Owner` set) never reach it.
    private readonly Dictionary<ScopeCtx, int> _hostTokens = new(ReferenceEqualityComparer.Instance);
    // The declaration identity of a property declared directly in a host-built level: per property
    // OBJECT; the declaring host object is the level's token above, never part of this id.
    private readonly Dictionary<Property, int> _hostPropertyIdentities = new(ReferenceEqualityComparer.Instance);
    private readonly Dictionary<DeclarationIdentity, int> _algorithmIdentities = new();
    // A declaring scope names its nonempty lists by the written-content class of its declaration's occurrences
    // (SharedDeclarations.ContentClass; empty lists are view 0). Component tokens are global across declarations: they
    // tell apart the lists of different declarations, and two differing lists a refused program claims for one.
    // When owned variants or shared alias literals need them, every owned node is annotated
    // coherently; ordinary source keeps its existing text.
    private readonly Dictionary<object, int> _componentIdentities = new(ReferenceEqualityComparer.Instance);
    private readonly bool _needsComponentProvenance;
    private int _nextIdentity;
    private ScopeCtx? _scope;
    private readonly bool _compact;
    private readonly object _globalContext = new();
    private readonly Dictionary<object, Dictionary<object, string>> _terms = new(ReferenceEqualityComparer.Instance);
    private readonly List<string> _definitions = [];

    private readonly bool _exposureLiterals;
    private readonly bool _provisional;

    public LeanAstEncoding(Algorithm root, LeanEncodingDomain domain, bool exposureLiterals = false, bool provisional = false)
    {
        _exposureLiterals = exposureLiterals;
        _provisional = provisional;
        RequireAdmissibleGraph(root, domain, provisional);
        _compact = NeedsCompactTerms(root);
        _sharing.VisitAlgorithm(root);
        _needsComponentProvenance = _sharing.NeedsComponentProvenance;
    }

    public LeanAstEncoding(Expr root, LeanEncodingDomain domain)
    {
        RequireAdmissibleGraph(root, domain);
        _compact = NeedsCompactTerms(root);
        _sharing.VisitExpr(root);
        _needsComponentProvenance = _sharing.NeedsComponentProvenance;
    }

    // Keep existing small and source-derived goldens byte-identical. Large host graphs use Lean
    // let terms: expanding a diamond into a tree costs exponentially more than its input graph.
    // This bottom-up estimate saturates, visits each graph node once, and never prints the tree.
    private static bool NeedsCompactTerms(object root)
    {
        const int InlineWorkLimit = 4096;
        var sizes = new Dictionary<object, int>(ReferenceEqualityComparer.Instance);
        var frames = new Stack<(object Node, int Next, int Size)>();
        frames.Push((root, 0, 1));
        var hasHost = false;
        var joins = 0;
        while (frames.TryPop(out var frame))
        {
            if (!AstStructuralPreflight.TryGetChild(frame.Node, frame.Next, out var child))
            {
                sizes[frame.Node] = frame.Size;
                hasHost |= frame.Node is ScopeCtx;
                if (frame.Node is Expr.SequenceConstruct or Expr.SequenceSpread) joins++;
                continue;
            }
            if (!sizes.TryGetValue(child, out var size))
            {
                frames.Push(frame);
                frames.Push((child, 0, 1));
            }
            else frames.Push((frame.Node, frame.Next + 1, Math.Min(InlineWorkLimit + 1, frame.Size + size)));
        }
        // Join spines have zero evaluator depth and may be arbitrarily long, even without hosts.
        return (hasHost && sizes[root] > InlineWorkLimit) || joins > EvaluationLimits.MaxSupportedAstDepth;
    }

    public string Complete(string body) => _definitions.Count == 0 ? body : $"({string.Concat(_definitions)}{body})";

    private object CurrentContext => (object?)_scope ?? _globalContext;

    private string Term(object node, object context, string type, Func<string> encode)
    {
        if (!_compact) return encode();
        if (!_terms.TryGetValue(node, out var contexts))
            _terms[node] = contexts = new(ReferenceEqualityComparer.Instance);
        if (contexts.TryGetValue(context, out var known)) return known;
        var value = encode();
        var name = $"hd{_definitions.Count}";
        _definitions.Add($"let {name} : {type} := {value}; ");
        contexts[context] = name;
        return name;
    }

    // AstWalker is recursive through internal join nodes. Match the evaluator's accepted domain
    // with an explicit stack here too; every non-join subtree still uses the ordinary visitor.
    private static void WalkJoinSpine(Expr root, HashSet<Expr> visited, Action<Expr> visitLeaf, Action<Expr> visitRepeated)
    {
        var pending = new Stack<Expr>();
        pending.Push(root);
        while (pending.TryPop(out var node))
        {
            if (node is not (Expr.SequenceConstruct or Expr.SequenceSpread)) { visitLeaf(node); continue; }
            if (!visited.Add(node)) { visitRepeated(node); continue; }
            if (node is Expr.SequenceConstruct join) { pending.Push(join.Right); pending.Push(join.Left); }
            else pending.Push(((Expr.SequenceSpread)node).Operand);
        }
    }

    /// <summary>
    /// Both domains need the evaluator's structural depth and cycle checks before printing.
    /// <see cref="AstStructuralPreflight.CheckDeferredBody"/> also reports deferred regions throughout
    /// the graph, including parent scopes. Its fresh memo belongs to this encoding. It requires no
    /// builtin registry lookup on host input, so the printer can diagnose unsupported builtin IDs.
    /// </summary>
    private static void RequireAdmissibleGraph(object root, LeanEncodingDomain domain, bool provisional = false)
    {
        const int maxDepth = EvaluationLimits.MaxSupportedAstDepth;
        var hasDeferredRegion = false;
        var rejection = domain switch
        {
            LeanEncodingDomain.EvaluatorEvidence => AstStructuralPreflight.CheckDeferredBody(
                root, maxDepth, new AstStructuralPreflight.DeferredAdmissionMemo(), out hasDeferredRegion),
            LeanEncodingDomain.SyntaxOnly => AstStructuralPreflight.Check(
                root, maxDepth, AstConsumerProfile.EvaluatorIterativeJoinSpines),
            _ => throw new ArgumentOutOfRangeException(nameof(domain), domain, "Unknown Lean encoding domain."),
        };
        if (rejection is { } structuralError)
        {
            throw new NotSupportedException(
                $"{nameof(LeanAstEncoder)} cannot encode a graph the evaluator's structural preflight refuses " +
                $"({structuralError.Kind}); a cyclic or over-deep host graph has no finite Lean term.");
        }

        if (hasDeferredRegion && !provisional)
            throw new NotSupportedException(DeferredRegionRefusal);
    }

    /// <summary>
    /// The one refusal of a tree outside the modeled domain because it holds a deferred module region
    /// (<see cref="LeanEncodingDomain.EvaluatorEvidence"/>). The text is constant, so the refusal is the
    /// same whichever placeholder, and however many, the graph holds.
    /// </summary>
    internal const string DeferredRegionRefusal =
        $"{nameof(LeanAstEncoder)} cannot encode a deferred module region as Lean evaluator evidence. " +
        "Its placeholder body is provisional. For diagnostic text use " +
        $"{nameof(LeanEncodingDomain)}.{nameof(LeanEncodingDomain.SyntaxOnly)}.";

    private int DeclarationIdentity(Property property, Algorithm owner)
    {
        // Lean withParent: the owner as wired under the current scope, narrowed to the variant
        // that has a parent (a builtin never owns a property, but the switch stays total).
        Algorithm rewiredOwner = owner switch
        {
            Algorithm.User user => user with { Parent = _scope?.Parent },
            Algorithm.Conditional family => family with { Parent = _scope?.Parent },
            Algorithm.Alias alias => alias with { Parent = _scope?.Parent },
            Algorithm.Builtin => owner,
        };
        var scopeIdentity = StructuralOwnerIdentity.FromOwner(rewiredOwner);
        if (!_identities.TryGetValue(scopeIdentity, out var byProperty))
            _identities[scopeIdentity] = byProperty = new(ReferenceEqualityComparer.Instance);
        // THE ONE DECLARATION RULE: a member of an occurrence whose own lists agree with an earlier one's is that one's
        // member, whichever record its list holds (SharedDeclarations.WrittenRecord).
        var written = _sharing.WrittenRecord(property);
        if (!byProperty.TryGetValue(written, out var identity))
            byProperty[written] = identity = _nextIdentity++;
        return identity;
    }

    /// <summary>
    /// The Lean host-scope token of the ORIGINAL host-built level <paramref name="scope"/>
    /// (<c>PropertyIdentity.host</c>): one per scope OBJECT, allocated on first emission, so C#'s
    /// by-reference identity of an ownerless level becomes an explicit Lean input (HOST-LEAN-O6).
    /// Record-equal copies, levels sharing a property list, and empty or opens-only levels each get
    /// their own token; the same object reached again gets its first one.
    /// </summary>
    private int HostToken(ScopeCtx scope)
    {
        if (!_hostTokens.TryGetValue(scope, out var token))
            _hostTokens[scope] = token = _hostTokens.Count;
        return token;
    }

    /// <summary>
    /// The shared Lean DECLARATION identity of <paramref name="property"/> as declared in a host-built
    /// level: one per property OBJECT (its declaration; the record of an earlier occurrence's agreeing list,
    /// <see cref="SharedDeclarations.WrittenRecord"/>), wherever it is declared. Which host OBJECT
    /// declares it is not a declaration fact: it is the level's host-scope token
    /// (<see cref="HostToken"/>), which every Lean identity built from the declaring chain reads
    /// (HOST-LEAN-O6). So one host object reached twice is one token with one declaration, and two
    /// host objects sharing a property, a property list, or a record <c>with</c> copy are two tokens
    /// over one declaration — C#'s (host object, property) binding. (HOST-DIFF-1 formerly encoded
    /// the host object INTO this id, per (scope object, property object); the token superseded it.)
    /// </summary>
    private int HostDeclarationIdentity(Property property)
    {
        var written = _sharing.WrittenRecord(property);
        if (!_hostPropertyIdentities.TryGetValue(written, out var identity))
            _hostPropertyIdentities[written] = identity = _nextIdentity++;
        return identity;
    }

    private string AlgorithmIdentity(Algorithm algorithm, int identity, bool module)
    {
        var kind = module ? "module" : "shared";
        if (!_needsComponentProvenance) return $"(.{kind} {identity})";
        // Zero denotes the resolution-equivalent pair of empty lists, including runtime-created
        // empty owners that carry no input component annotation.
        if (algorithm.Opens.Count == 0 && algorithm.Properties.Count == 0)
            return $"(.{kind}View {identity} 0)";
        // One view per written content of a declaration's own lists (SharedDeclarations.ContentClass): every
        // occurrence of an admitted declaration carries one, and a refused copy that changed a list another.
        var components = _sharing.ContentClass(algorithm);
        if (!_componentIdentities.TryGetValue(components, out var view))
        {
            view = _componentIdentities.Count + 1;
            _componentIdentities.Add(components, view);
        }
        return $"(.{kind}View {identity} {view})";
    }

    // Two graph-bounded walks preserve host sharing without confusing equal
    // bodies with one declaration. A repeated subtree marks all its properties.
    // The base AstWalker visits an algorithm's executable children only, never its
    // pre-wired Parent scope chain, so both walks visit parent scopes explicitly
    // (HOST-DIFF-1): a scope's open targets, its properties and its own parent, each
    // scope OBJECT once (reference identity, never record equality: two equal scope
    // objects are two scopes); a scope reached again marks everything under it.
    private sealed class SharedDeclarations : AstWalker
    {
        private readonly HashSet<Algorithm> _algorithms = new(ReferenceEqualityComparer.Instance);
        private readonly HashSet<DeclarationIdentity> _declarations = new();
        private readonly HashSet<DeclarationIdentity> _sharedDeclarations = new();
        private readonly HashSet<Expr> _expressions = new(ReferenceEqualityComparer.Instance);
        private readonly HashSet<Property> _properties = new(ReferenceEqualityComparer.Instance);
        private readonly HashSet<ScopeCtx> _scopes = new(ReferenceEqualityComparer.Instance);
        private readonly SharedMarker _marker = new();
        // THE ONE DECLARATION RULE: the written contents of each declaration's own lists, each by its first occurrence in
        // walk order, and the class of every occurrence compared. An occurrence whose lists agree with an earlier class's
        // (WrittenDeclarations.SameWrittenList, SameDeclarations) presents that class's lists whatever objects it holds,
        // and its member records are that class's members (`_writtenRecords`), sharing one Lean property identity like
        // one record reached twice. A second class of one declaration is a copy that changed a list, which both engines
        // refuse.
        private readonly Dictionary<DeclarationIdentity, List<Algorithm>> _contentClasses = new();
        private readonly Dictionary<Algorithm, Algorithm> _classOf = new(ReferenceEqualityComparer.Instance);
        private readonly Dictionary<Property, Property> _writtenRecords = new(ReferenceEqualityComparer.Instance);
        private readonly HashSet<Property> _recordsWithCopies = new(ReferenceEqualityComparer.Instance);
        private readonly HashSet<Algorithm.Alias> _literalAliases = new(ReferenceEqualityComparer.Instance);
        private bool _hasOwnedVariants;
        public bool NeedsComponentProvenance => _hasOwnedVariants || _literalAliases.Any(Contains);
        public bool Contains(Property property) => _marker.Properties.Contains(property) || _recordsWithCopies.Contains(property);
        public bool Contains(Algorithm algorithm) => _marker.Algorithms.Contains(algorithm)
            || HasDeclarationCopies(algorithm);
        protected override bool VisitsExplicitParameterDeclarations => false;
        public override void VisitAlgorithm(Algorithm algorithm)
        {
            if (algorithm.Declaration is { } ownerDeclaration)
                _hasOwnedVariants |= !ReferenceEquals(ContentClass(algorithm), _contentClasses[ownerDeclaration][0]);
            // A host `with` copy is another object representing the SAME declaration.
            // Visit distinct object graphs normally (a copy a refused program changed may have
            // different children), but give every copy of a repeated declaration the same Lean shared id.
            if (_algorithms.Add(algorithm))
            {
                if (algorithm.Declaration is { } declaration && !_declarations.Add(declaration))
                    _sharedDeclarations.Add(declaration);
                base.VisitAlgorithm(algorithm);
                VisitScope(algorithm.Parent);
            }
            else _marker.VisitAlgorithm(algorithm);
        }
        public bool HasDeclarationCopies(Algorithm algorithm)
            => algorithm.Declaration is { } declaration && _sharedDeclarations.Contains(declaration);

        /// <summary>
        /// The written-content class of <paramref name="algorithm"/>'s own lists among the occurrences of its declaration:
        /// the first occurrence, in the order asked, whose <c>open</c> targets and own declarations agree with its own.
        /// An algorithm without a declaration is a class of its own.
        /// </summary>
        public object ContentClass(Algorithm algorithm)
        {
            if (algorithm.Declaration is not { } declaration)
                return algorithm;
            if (_classOf.TryGetValue(algorithm, out var known))
                return known;
            if (!_contentClasses.TryGetValue(declaration, out var classes))
                _contentClasses.Add(declaration, classes = []);
            var representative = classes.FirstOrDefault(first => SameOwnLists(first, algorithm));
            if (representative is null)
                classes.Add(representative = algorithm);
            else if (!ReferenceEquals(representative, algorithm))
            {
                // A union of the two members' classes, joined root to root: a record an earlier class already joined
                // (one record held by copies of two declarations) keeps that link, and the two classes become one.
                for (var index = 0; index < algorithm.Properties.Count; index++)
                {
                    var (record, first) = (algorithm.Properties[index], WrittenRecord(representative.Properties[index]));
                    var root = WrittenRecord(record);
                    if (ReferenceEquals(root, first))
                        continue;
                    _writtenRecords[root] = first;
                    _recordsWithCopies.Add(record);
                    _recordsWithCopies.Add(root);
                    _recordsWithCopies.Add(first);
                }
            }
            _classOf.Add(algorithm, representative);
            return representative;
        }

        /// <summary>The record that stands for <paramref name="property"/>: the first record of its member.</summary>
        public Property WrittenRecord(Property property)
        {
            while (_writtenRecords.TryGetValue(property, out var first))
                property = first;
            return property;
        }

        private static bool SameOwnLists(Algorithm first, Algorithm next)
            => ReferenceEquals(first, next)
                || (WrittenDeclarations.SameWrittenList(first.Opens, next.Opens, work: null)
                    && WrittenDeclarations.SameDeclarations(first.Properties, next.Properties, work: null));
        public override void VisitExpr(Expr expression)
        {
            if (expression is Expr.AlgorithmExpr { Algorithm: Algorithm.Alias literal }) _literalAliases.Add(literal);
            if (expression is Expr.SequenceConstruct or Expr.SequenceSpread)
            {
                WalkJoinSpine(expression, _expressions, VisitExpr, _marker.VisitExpr);
                return;
            }
            if (_expressions.Add(expression)) base.VisitExpr(expression);
            else _marker.VisitExpr(expression);
        }
        protected override void VisitProperty(Property property)
        {
            if (!_properties.Add(property)) _marker.Properties.Add(property);
            base.VisitProperty(property);
        }
        private void VisitScope(ScopeCtx? scope)
        {
            if (scope is null) return;
            if (!_scopes.Add(scope))
            {
                _marker.VisitScope(scope);
                return;
            }

            foreach (var open in scope.Opens)
                VisitOpenExpression(open);
            foreach (var property in scope.Properties)
                VisitProperty(property);
            VisitScope(scope.Parent);
        }
    }

    private sealed class SharedMarker : AstWalker
    {
        public readonly HashSet<Algorithm> Algorithms = new(ReferenceEqualityComparer.Instance);
        private readonly HashSet<Expr> _expressions = new(ReferenceEqualityComparer.Instance);
        private readonly HashSet<ScopeCtx> _scopes = new(ReferenceEqualityComparer.Instance);
        public readonly HashSet<Property> Properties = new(ReferenceEqualityComparer.Instance);
        protected override bool VisitsExplicitParameterDeclarations => false;
        public override void VisitAlgorithm(Algorithm algorithm)
        {
            if (Algorithms.Add(algorithm))
            {
                base.VisitAlgorithm(algorithm);
                VisitScope(algorithm.Parent);
            }
        }
        public override void VisitExpr(Expr expression)
        {
            if (expression is Expr.SequenceConstruct or Expr.SequenceSpread)
            {
                WalkJoinSpine(expression, _expressions, VisitExpr, static _ => { });
                return;
            }
            if (_expressions.Add(expression)) base.VisitExpr(expression);
        }
        protected override void VisitProperty(Property property)
        {
            Properties.Add(property);
            base.VisitProperty(property);
        }
        public void VisitScope(ScopeCtx? scope)
        {
            if (scope is null || !_scopes.Add(scope)) return;
            foreach (var open in scope.Opens)
                VisitOpenExpression(open);
            foreach (var property in scope.Properties)
                VisitProperty(property);
            VisitScope(scope.Parent);
        }
    }

    /// <summary>Encodes a parsed root algorithm as a Lean <c>.algorithmExpr (alg ...)</c> program.</summary>
    public string EncodeProgram(Algorithm root) => $".algorithmExpr {EncodeAlgorithm(root)}";

    /// <summary>
    /// Bare encoding, suitable where a delimiter already separates terms (list
    /// elements). Use <see cref="Arg"/> for anything in Lean application
    /// position, which needs parentheses around multi-token terms.
    /// </summary>
    public string EncodeExpr(Expr expr)
        => expr is Expr.SequenceConstruct or Expr.SequenceSpread
            ? EncodeJoinSpine(expr)
            : Term(expr, CurrentContext, "Expr", () => EncodeExprCore(expr));

    private string EncodeJoinSpine(Expr root)
    {
        var context = CurrentContext;
        var encoded = new Dictionary<Expr, string>(ReferenceEqualityComparer.Instance);
        var pending = new Stack<(Expr Node, bool Complete)>();
        pending.Push((root, false));
        while (pending.TryPop(out var frame))
        {
            if (encoded.ContainsKey(frame.Node)) continue;
            if (_compact && _terms.TryGetValue(frame.Node, out var contexts) && contexts.TryGetValue(context, out var known))
            {
                encoded[frame.Node] = known;
                continue;
            }
            if (frame.Node is not (Expr.SequenceConstruct or Expr.SequenceSpread))
            {
                encoded[frame.Node] = EncodeExpr(frame.Node);
                continue;
            }
            if (!frame.Complete)
            {
                pending.Push((frame.Node, true));
                if (frame.Node is Expr.SequenceConstruct join) { pending.Push((join.Right, false)); pending.Push((join.Left, false)); }
                else pending.Push((((Expr.SequenceSpread)frame.Node).Operand, false));
                continue;
            }
            static string Argument(string value) => value.StartsWith('(') ? value : $"({value})";
            var body = frame.Node is Expr.SequenceConstruct construct
                ? $"(.sequenceConstruct {Argument(encoded[construct.Left])} {Argument(encoded[construct.Right])})"
                : $"(.sequenceSpread {Argument(encoded[((Expr.SequenceSpread)frame.Node).Operand])})";
            encoded[frame.Node] = Term(frame.Node, context, "Expr", () => body);
        }
        return encoded[root];
    }

    private string EncodeExprCore(Expr expr) => expr switch
    {
        Expr.Call call when _provisional && call.TryGetUnresolvedLoadArguments(out var slots) =>
            slots.Count == 1 && slots[0] is Expr.StringLiteral url
                ? $"(pendingExposureModule {EncodeLiteralString(url.Value, true)})"
                : throw new NotSupportedException("A provisional load without one literal URL has no admitted module namespace."),
        Expr.Num(var value) => $".num {EncodeLiteralNumber(value, _exposureLiterals)}",
        Expr.StringLiteral(var value) => $".stringLiteral {EncodeLiteralString(value, _exposureLiterals)}",
        Expr.BoolLiteral(var value) => $".boolLiteral {EncodeBool(value)}",
        Expr.EmptySequence(var depth) => EncodeEmptySequence(depth),
        Expr.Resolve(var name) => $".resolve {Quote(name)}",
        Expr.Param(var name) => $".param {Quote(name)}",
        Expr.AlgorithmExpr(var algorithm) => $"(.algorithmExpr {EncodeAlgorithm(algorithm)})",
        Expr.Capture(var captureBody) => $"(.capture [{EncodeList(captureBody, EncodeExpr)}])",
        Expr.ListLiteral(var items) => $"(.listLiteral [{EncodeList(items, EncodeExpr)}])",
        // Declaration-level output spreading is front-end elaboration with no Lean counterpart, ignored here BY
        // DESIGN (reviewed): a spread the front end inserted for a marked declaration
        // (`Expr.SequenceSpread.InsertedFor`) IS the written spread, so it encodes as the ordinary
        // `.sequenceSpread`, and the declaration's marker (`Algorithm.OutputSpread`) is never encoded — Lean
        // evaluates the inserted spreads and never checks where they were inserted.
        Expr.SequenceSpread(var operand) => $"(.sequenceSpread {Arg(operand)})",
        Expr.Unary(var op, var operand) => $"(.unary .{EncodeUnaryOp(op)} {Arg(operand)})",
        Expr.Binary(var op, var left, var right) =>
            $"(.binary .{EncodeBinaryOp(op)} {Arg(left)} {Arg(right)})",
        // A comparison chain encodes as the flat chain it is: the first operand and one
        // `{ op, operand }` link per written comparison, never nested binaries.
        Expr.Comparison(var first, var links) =>
            $"(.comparison {Arg(first)} [{EncodeList(links, EncodeComparisonLink)}])",
        Expr.Index(var target, var selectors) => $"(.index {Arg(target)} [{EncodeList(selectors, EncodeExpr)}])",
        // INTERNAL node: the parser never produces it, but the internal-node
        // differential cases hand-construct it, and their Lean text is derived
        // from the same constructed AST the C# side observes.
        Expr.SequenceConstruct(var left, var right) =>
            $"(.sequenceConstruct {Arg(left)} {Arg(right)})",
        Expr.DotCall dotCall => EncodeDotCall(dotCall),
        Expr.Call(var callee, var args) => $"(.call {Arg(callee)} {EncodeBundle(args)})",
        // DELIBERATELY refused: elaboration consumes and strips Grace, and the Lean core
        // does not model natives (NativeCall exists only inside prelude/host wrapper
        // bodies). The switch is compiler-exhaustive over the closed Expr hierarchy, so a
        // new variant must be encoded or refused here explicitly — never approximated.
        Expr.Grace or Expr.NativeCall => throw new NotSupportedException(
            $"{nameof(LeanAstEncoder)} does not cover {expr.GetType().Name}. " +
            "Add it deliberately rather than letting the encoder approximate."),
    };

    /// <summary>Encoding for Lean application position: parenthesized unless already delimited.</summary>
    private string Arg(Expr expr)
    {
        var encoded = EncodeExpr(expr);
        return encoded.StartsWith('(') ? encoded : $"({encoded})";
    }

    /// <summary>
    /// Serializes the ELABORATED dot-edge decision: an edge whose fallback is
    /// the default <c>Resolve(Name)</c> uses the `Expr.dotCall` smart
    /// constructor (definitionally the same node), while a Param-bound
    /// fallback is spelled with the full <c>.dotMember</c> constructor so the
    /// Lean guard evaluates the same front-end decision the C# runtime
    /// consumes. (A graced dot source encodes identically to its ungraced
    /// twin: Grace is consumed before encoding.)
    /// </summary>
    private string EncodeDotCall(Expr.DotCall dotCall)
    {
        var argsEncoding = dotCall.Args is null ? "none" : $"(some {EncodeBundle(dotCall.Args)})";
        var fallback = dotCall.EffectiveLexicalFallback;
        if (fallback is Expr.Resolve(var fallbackName)
            && string.Equals(fallbackName, dotCall.Name, StringComparison.Ordinal))
        {
            return $"(.dotCall {Arg(dotCall.Target)} {Quote(dotCall.Name)} {argsEncoding})";
        }

        return $"(.dotMember {Arg(dotCall.Target)} {Quote(dotCall.Name)} {Arg(fallback)} {argsEncoding})";
    }

    /// <summary>Call/dot-call argument bundle: a plain Lean list of the slot expressions.</summary>
    private string EncodeBundle(OutputBundle args) => $"[{EncodeList(args, EncodeExpr)}]";

    public string EncodeAlgorithm(Algorithm algorithm)
        => algorithm is Algorithm.Builtin builtin
            ? EncodeBuiltin(builtin)
            : Term(algorithm, CurrentContext, "Algorithm", () => EncodeAlgorithmInContext(algorithm));

    /// <summary>
    /// An INLINE builtin: a host-built <c>Expr.AlgorithmExpr</c> whose algorithm is the builtin itself
    /// (Lean <c>Algorithm.builtin</c>, which has no parent, opens, properties or declaration identity,
    /// so it is a constant term: no scope, no sharing identity). Only <c>tick</c> is admitted — the
    /// effect the host-built corpora use to count evaluations of a self-contained property
    /// (EXPORTED-DETACHED, November 2026: an exported property is evaluated detached, so the former
    /// witness, a body reading a name it does not bind from its caller, is refused). Every other
    /// builtin stays excluded: add one deliberately, with its Lean constructor and a reviewed golden.
    /// </summary>
    private static string EncodeBuiltin(Algorithm.Builtin builtin)
        => builtin.Id == BuiltinId.tick
            ? "(Algorithm.builtin .tickBuiltin)"
            : throw new NotSupportedException(
                $"{nameof(LeanAstEncoder)} encodes the inline builtin 'tick' only, not '{builtin.Id}': " +
                "a builtin is a prelude member, never part of a source program.");

    private string EncodeAlgorithmInContext(Algorithm algorithm)
    {
        var parent = _scope;
        // A loaded module is a source unit rooted at the prelude (Q-31 H-P): it has no enclosing
        // scope wherever it is held, and its ONE declaration (Q-32 I-U) is marked so Lean wires it
        // at the chain's root level (`PropertyIdentity.module`, `Algorithm.withParent`).
        var isModule = algorithm.IsModuleRoot;
        // A PRE-WIRED parent (a host-built `Algorithm.Parent`, HOST-DIFF-1) is the algorithm's own
        // lexical parent and is encoded with it; only an unwired algorithm takes the encoder's
        // enclosing scope, which both evaluators wire it under.
        // The scope stands for the EVALUATOR-OWNED level of `algorithm`, so it carries that owner:
        // an ownerless level would count as a host object by reference (HOST-NESTED-1), and this
        // per-traversal record would split one declaration reached twice.
        _scope = new ScopeCtx(algorithm.Parent ?? (isModule ? null : parent), algorithm.Opens, algorithm.Properties)
        {
            Owner = algorithm,
        };
        try
        {
            var encoded = EncodeAlgorithmCore(algorithm);
            if (algorithm.Parent is { } wired)
                encoded = $"(Algorithm.withParent (some {EncodeScope(wired)}) {encoded})";
            if (isModule)
            {
                var module = algorithm.Declaration
                    ?? throw new NotSupportedException("A loaded module must have a declaration identity.");
                if (!_algorithmIdentities.TryGetValue(module, out var moduleIdentity))
                    _algorithmIdentities[module] = moduleIdentity = _algorithmIdentities.Count;
                return $"(Algorithm.withDeclarationId (some {AlgorithmIdentity(algorithm, moduleIdentity, module: true)}) {encoded})";
            }

            if (!_sharing.Contains(algorithm) && !_needsComponentProvenance) return encoded;
            var declaration = algorithm.Declaration
                ?? throw new NotSupportedException("A shared algorithm must have a declaration identity.");
            if (!_algorithmIdentities.TryGetValue(declaration, out var identity))
                _algorithmIdentities[declaration] = identity = _algorithmIdentities.Count;
            return $"(Algorithm.withDeclarationId (some {AlgorithmIdentity(algorithm, identity, module: false)}) {encoded})";
        }
        finally { _scope = parent; }
    }

    private string EncodeOpens(IReadOnlyList<Expr> opens)
    {
        // Inline open providers are wired to the global prelude, not the opener.
        // Its common outer scope adds no distinguishing identity within a run.
        var opener = _scope;
        _scope = null;
        try { return EncodeList(opens, EncodeExpr); }
        finally { _scope = opener; }
    }

    /// <summary>
    /// A host-built <see cref="ScopeCtx"/> level as the Lean <c>ScopeCtx.mk</c> it is, with its own
    /// parent chain inner to outer: <c>ScopeCtx.mk parent params opens props output branches
    /// activation declarationId</c>. A host level is OWNERLESS — no owner body (its Lean
    /// <c>output</c>/<c>branches</c>, which retain an owner's body for scope reconstruction, are
    /// empty: Lean reconstructs only evaluator-owned scopes, and the host level reaches lookup only
    /// through its opens and properties) and no activation; its identity slot holds the OBJECT's
    /// host-scope token <c>some (.host n)</c> (<see cref="HostToken"/>). Its properties are declared
    /// IN this level (their values resolve names under it, Lean <c>lookupInParentsStructuralProperty</c>),
    /// and a property reached more than once carries its per-property-object declaration identity
    /// (<see cref="HostDeclarationIdentity"/>). An evaluator-created scope (internal
    /// <see cref="ScopeCtx.Owner"/> / <see cref="ScopeCtx.Activation"/>) is runtime state no input AST
    /// carries, so it is refused rather than encoded as an ownerless level.
    /// </summary>
    private string EncodeScope(ScopeCtx scope)
        => Term(scope, _globalContext, "ScopeCtx", () => EncodeScopeCore(scope));

    private string EncodeScopeCore(ScopeCtx scope)
    {
        if (scope.Owner is not null || scope.Activation is not null)
        {
            throw new NotSupportedException(
                $"{nameof(LeanAstEncoder)} cannot encode an evaluator-created ScopeCtx (owner " +
                $"{(scope.Owner is null ? "none" : scope.Owner.GetType().Name)}, activation " +
                $"{(scope.Activation is null ? "none" : "present")}); owner bodies and activations are runtime state " +
                "with no stable input-AST encoding, and dropping them would encode a different (ownerless) level.");
        }

        var outer = scope.Parent is { } parent ? $"(some {EncodeScope(parent)})" : "none";
        var token = HostToken(scope);
        var enclosing = _scope;
        _scope = scope;
        try
        {
            var parameters = EncodeList(scope.Parameters, Quote);
            var opens = EncodeOpens(scope.Opens);
            var properties = EncodeList(scope.Properties, property => EncodePropertyCore(property,
                _sharing.Contains(property) ? HostDeclarationIdentity(property) : null));
            return $"(ScopeCtx.mk {outer} [{parameters}] [{opens}] [{properties}] [] [] none (some (.host {token})))";
        }
        finally { _scope = enclosing; }
    }

    private string EncodeAlgorithmCore(Algorithm algorithm)
    {
        if (algorithm is Algorithm.Conditional conditional)
        {
            var conditionalOpens = EncodeOpens(conditional.Opens);
            var branches = EncodeList(
                conditional.Branches,
                branch => $"⟨{EncodePattern(branch.Pattern, _exposureLiterals)}, {EncodeAlgorithm(branch.Body)}⟩");
            if (!_exposureLiterals)
            {
                foreach (var branch in conditional.Branches)
                    RequireParsedPatternRepresentations(branch.Pattern);
                if (_sharing.HasDeclarationCopies(conditional))
                {
                    foreach (var open in conditional.Opens)
                        RequireParsedLiteralRepresentations(open, "in a copied declaration's own open target");
                }
            }
            return $"(.conditional none [{conditionalOpens}] [{branches}])";
        }

        if (algorithm is Algorithm.Alias alias)
        {
            // Lean `Algorithm.alias parent opens properties target declarationId reference`: the
            // binding's own scope and its written target, resolved by the Lean evaluator in the
            // alias's own scope; a structural forwarding carrier (M4★, `IsReference` false) spells
            // `reference := false`, a transparent reference keeps the default.
            var aliasOpens = EncodeOpens(alias.Opens);
            var aliasProperties = EncodeList(alias.Properties, property => EncodeProperty(property, alias));
            var target = EncodeExpr(alias.Target);
            if (!_exposureLiterals)
            {
                RequireParsedLiteralRepresentations(alias.Target);
                foreach (var open in alias.Opens)
                    RequireParsedLiteralRepresentations(open);
            }
            return alias.IsReference
                ? $"(.alias none [{aliasOpens}] [{aliasProperties}] ({target}))"
                : $"(.alias none [{aliasOpens}] [{aliasProperties}] ({target}) none false)";
        }

        if (algorithm is not Algorithm.User user)
        {
            throw new NotSupportedException(
                $"{nameof(LeanAstEncoder)} covers Algorithm.User, Algorithm.Conditional and Algorithm.Alias, " +
                $"not {algorithm.GetType().Name}.");
        }

        var opens = EncodeOpens(user.Opens);
        var properties = EncodeList(user.Properties, property => EncodeProperty(property, user));
        var output = EncodeList(user.Output, EncodeExpr);
        if (!_exposureLiterals && _sharing.HasDeclarationCopies(user))
        {
            foreach (var row in user.Output)
                RequireParsedLiteralRepresentations(row, "in a copied declaration's output row");
            foreach (var open in user.Opens)
                RequireParsedLiteralRepresentations(open, "in a copied declaration's own open target");
        }
        var (constructor, parameters) = EncodeParameterChannel(user);
        return $"({constructor} [{parameters}] [{opens}] [{properties}] [{output}])";
    }

    /// <summary>
    /// Encodes the parameter channel through the least-powerful faithful Lean
    /// constructor, mirroring how the corpora spell the three shapes:
    /// <c>alg [names]</c> for all-normal flat captures,
    /// <c>algWithParameters [{ name, kind }]</c> once a collecting capture
    /// appears, and <c>algWithParameterPatterns [...]</c> once any structural
    /// (sequence or list) pattern appears. The Lean helpers derive the flattened
    /// parameter list from the patterns exactly as the C# tree does: a user
    /// algorithm stores ONE channel (<see cref="Algorithm.User.ParameterPatterns"/>)
    /// and <see cref="Algorithm.User.Parameters"/> is its projection, so the two
    /// can no longer disagree and the encoder reads the stored patterns alone.
    /// </summary>
    private static (string Constructor, string Parameters) EncodeParameterChannel(Algorithm.User user)
    {
        var patterns = user.ParameterPatterns;
        if (patterns.Any(static pattern => pattern is not CaptureParameterPattern))
        {
            return ("algWithParameterPatterns", EncodeList(patterns, EncodeParameterPattern));
        }

        var captures = patterns.Cast<CaptureParameterPattern>().ToList();
        if (captures.Any(static capture => capture.Kind != ParameterKind.Normal))
        {
            return ("algWithParameters", EncodeList(captures, EncodeCallableParameter));
        }

        return ("alg", EncodeList(captures, capture => Quote(capture.Name)));
    }

    /// <summary>Lean <c>CallableParameter</c> anonymous-structure spelling.</summary>
    private static string EncodeCallableParameter(CaptureParameterPattern capture) => capture.Kind switch
    {
        ParameterKind.Normal => $"{{ name := {Quote(capture.Name)} }}",
        ParameterKind.Collecting => $"{{ name := {Quote(capture.Name)}, kind := .collecting }}",
        ParameterKind.Meta => $"{{ name := {Quote(capture.Name)}, kind := .metaRef }}",
        _ => throw new NotSupportedException($"Unhandled parameter kind '{capture.Kind}'."),
    };

    /// <summary>
    /// Lean <c>ParameterPattern</c> constructor spelling. Pattern SHAPE and KIND are
    /// load-bearing: <c>F((x, y))</c>, <c>F([x, y])</c> and the flat <c>F(x, y)</c> are
    /// three different programs, and the flattened <see cref="Algorithm.User.Parameters"/>
    /// list cannot distinguish them — the original Track 9 failure mode. Encoding the
    /// pattern tree keeps the distinction. Compiler-exhaustive over the closed
    /// ParameterPattern hierarchy: a new variant fails this build until the encoder covers it.
    /// </summary>
    private static string EncodeParameterPattern(ParameterPattern pattern) => pattern switch
    {
        CaptureParameterPattern capture => $".capture {EncodeCallableParameter(capture)}",
        SequenceValueParameterPattern(var items) =>
            $".sequenceValue [{EncodeList(items, EncodeParameterPattern)}]",
        ListValueParameterPattern(var items) =>
            $".listValue [{EncodeList(items, EncodeParameterPattern)}]",
        UnpackingParameterPattern(var items) =>
            $".unpacking [{EncodeList(items, EncodeParameterPattern)}]",
    };

    /// <summary>
    /// Encodes visibility AND exposure. Both matter: <c>open</c> selects a member only
    /// when it is public, structural dot access ignores visibility entirely, and a
    /// local-only member's required ancestor parameter names decide from which sites
    /// either channel may use it (Lean <c>memberAccessible?</c>).
    /// </summary>
    public string EncodeProperty(Property property, Algorithm? owner = null)
        => EncodePropertyCore(property,
            owner is not null && _sharing.Contains(property) ? DeclarationIdentity(property, owner) : null);

    private string EncodePropertyCore(Property property, int? sharedIdentity)
    {
        var value = EncodeAlgorithm(property.Value);
        var encoded = (property.IsPublic, property.Exposure) switch
        {
            (false, PropertyExposure.Exported) => $"privateProp {Quote(property.Name)} {value}",
            (true, PropertyExposure.Exported) => $"publicProp {Quote(property.Name)} {value}",
            (false, var exposure) => $"privateLocalProp {Quote(property.Name)} {EncodeExposure(exposure, property.RequiredAncestorParameters)} {value}",
            (true, var exposure) => $"publicLocalProp {Quote(property.Name)} {EncodeExposure(exposure, property.RequiredAncestorParameters)} {value}",
        };
        if (property.CaptureRequirements is { } requirements && EncodesOwnerDepths(property, requirements))
        {
            var owners = string.Join(", ", requirements.Select(r =>
                $"({Quote(r.Name)}, {(r.OwnerDepth < 0 ? "none" : $"some {r.OwnerDepth}")})"));
            encoded = $"{{ ({encoded}) with requiredOwnerDepths := some [{owners}] }}";
        }
        return sharedIdentity is { } identity
            ? $"{{ ({encoded}) with identity := some (.shared {identity}) }}"
            : encoded;
    }

    /// <summary>
    /// Whether exact owner metadata is emitted as Lean <c>requiredOwnerDepths := some [...]</c>.
    /// A nonempty list always is. An EMPTY list is emitted only where its presence can change
    /// accessibility: a captured local-only member that names required inputs. Lean's
    /// <c>memberAccessible?</c> and C#'s <c>Evaluator.IsAccessibleFrom</c> then accept every site
    /// with a lexical head, while absence falls back to each name's nearest owner (KL-04). Anywhere
    /// else it is elided as absence, which the access rule cannot tell apart: exported and
    /// conditional members never consult it, and with no names both branches accept. Every
    /// elaborated member without captures carries such an empty list.
    /// </summary>
    private static bool EncodesOwnerDepths(Property property, IReadOnlyList<CapturedParameterRequirement> requirements)
        => requirements.Count > 0
            || (property.Exposure == PropertyExposure.LocalOnlyCapturedAncestorParameters
                && property.RequiredAncestorParameters.Count > 0);

    /// <summary>
    /// Conditional clause head. Pattern SHAPE and KIND are load-bearing: a nested
    /// <c>sequenceValue</c> (written <c>F((x, y))</c>) matches sequences only, a
    /// <c>listValue</c> (written <c>F([x, y])</c>) lists only, and a bare <c>bind</c>
    /// head (written <c>F(x)</c>) any value. A COLLECTING binder keeps its kind (Q-47): it is
    /// Lean's <c>.bind name true</c>, never the fixed <c>.bind name</c>, wherever it stands — Lean's
    /// own validation refuses the positions the language does (a collector directly among a
    /// family's call arguments), so the encoder decides nothing. Compiler-exhaustive over the closed
    /// Pattern hierarchy: a new variant fails this build until the encoder covers it.
    /// </summary>
    public static string EncodePattern(Pattern pattern, bool exposureLiterals = false) => pattern switch
    {
        Pattern.Bind { ParameterKind: ParameterKind.Collecting } collecting => $".bind {Quote(collecting.Name)} true",
        Pattern.Bind { ParameterKind: ParameterKind.Meta } =>
            throw new NotSupportedException("Lean clause binders cannot represent META bindings."),
        Pattern.Bind(var name) => $".bind {Quote(name)}",
        Pattern.LitInt(var value) => $".litInt {EncodeLiteralNumber(value, exposureLiterals)}",
        Pattern.LitString(var value) => $".litString {EncodeLiteralString(value, exposureLiterals)}",
        Pattern.LitBool(var value) => $".litBool {EncodeBool(value)}",
        Pattern.SequenceValue(var items) => $".sequenceValue [{EncodeList(items, item => EncodePattern(item, exposureLiterals))}]",
        Pattern.ListValue(var items) => $".listValue [{EncodeList(items, item => EncodePattern(item, exposureLiterals))}]",
    };

    /// <summary>Lean's `Bool` literals are spelled exactly like KatLang's.</summary>
    private static string EncodeBool(bool value) => value ? "true" : "false";

    private static string EncodeExposure(PropertyExposure exposure, IReadOnlyList<string> requiredAncestorParameters) => exposure switch
    {
        PropertyExposure.LocalOnlyCapturedAncestorParameters =>
            $"(.localCapturedAncestorParams [{EncodeList(requiredAncestorParameters, Quote)}])",
        PropertyExposure.LocalOnlyConditionalAlgorithm => ".localConditional",
        _ => throw new NotSupportedException($"Unhandled exposure '{exposure}'."),
    };

    /// <summary>One chain link as the Lean structure literal <c>{ op := .lt, operand := … }</c>.</summary>
    private string EncodeComparisonLink(ComparisonLink link)
        => $"{{ op := .{EncodeComparisonOp(link.Op)}, operand := {Arg(link.Operand)} }}";

    private static string EncodeComparisonOp(ComparisonOp op) => op switch
    {
        ComparisonOp.Lt => "lt",
        ComparisonOp.Gt => "gt",
        ComparisonOp.Le => "le",
        ComparisonOp.Ge => "ge",
        ComparisonOp.Eq => "eq",
        ComparisonOp.Ne => "ne",
        _ => throw new NotSupportedException($"Unhandled comparison operator '{op}'."),
    };

    private static string EncodeBinaryOp(BinaryOp op) => op switch
    {
        BinaryOp.Add => "add",
        BinaryOp.Sub => "sub",
        BinaryOp.Mul => "mul",
        BinaryOp.Div => "div",
        BinaryOp.IDiv => "idiv",
        BinaryOp.Mod => "mod",
        BinaryOp.Pow => "pow",
        BinaryOp.And => "and",
        BinaryOp.Or => "or",
        BinaryOp.Xor => "xor",
        _ => throw new NotSupportedException($"Unhandled binary operator '{op}'."),
    };

    private static string EncodeUnaryOp(UnaryOp op) => op switch
    {
        UnaryOp.Minus => "minus",
        UnaryOp.Not => "not",
        _ => throw new NotSupportedException($"Unhandled unary operator '{op}'."),
    };

    /// <summary>
    /// Lean <c>.num</c> takes an <c>Int</c>: a finite, exactly integral
    /// Decimal128 value is encoded by value in fixed-point form when that is
    /// also how the runtime renders it — an exponent spelling such as
    /// <c>1e3</c> renders and encodes as <c>1000</c>. Fractions, non-finite
    /// values, and negative zero are outside the Lean Int model and are refused
    /// rather than normalized to a different value; so is an integral value
    /// whose invariant rendering keeps a Decimal128 quantum (<c>1.0</c>,
    /// <c>10.0</c>, <c>100e-2</c>): <c>Decimal128.IsInteger</c> ignores the
    /// quantum, but the runtime displays it (<c>1.0 + 2.0</c> is <c>3.0</c>)
    /// where a Lean Int program observes <c>3</c>, so <c>.num 1</c> would
    /// fabricate a Lean/C# divergence out of the encoder itself. Quantum is the
    /// Decimal128-only numeric tier (the numeric row in
    /// <c>dotnet/src/KatLang/SEMANTIC-ALIGNMENT.md</c>); a case that needs it is
    /// excluded with a <c>LeanExclusionReason</c>, never given a Lean encoding.
    /// Encoding by value is faithful where a number is evaluated. Where the one
    /// declaration rule (<c>WrittenDeclarations</c>) compares it as written data —
    /// an alias's target and its own open targets — <see cref="RequireParsedLiteralRepresentations"/>
    /// also refuses a representation other than the one its digits parse to, and so does
    /// <see cref="RequireParsedPatternRepresentations"/> in a clause family's
    /// branch patterns. For output rows and an algorithm's own open targets, that
    /// comparison arises only between distinct algorithm objects with the same
    /// declaration identity. A declaration without another copy keeps its ordinary
    /// integer encoding.
    /// </summary>
    private static string EncodeNumber(Decimal128 value)
    {
        var display = KatLang.Rendering.ValueTextRenderer.FormatNumberInvariant(value);
        if (!Decimal128.IsFinite(value) || !Decimal128.IsInteger(value))
        {
            throw new NotSupportedException(
                $"{nameof(LeanAstEncoder)} cannot encode the non-integer or non-finite number '{display}'; " +
                "the Lean core models Int, so a case with fractional or non-finite " +
                "literals must be excluded explicitly (decimal semantics are a documented model divergence).");
        }

        if (value == Decimal128.Zero && Decimal128.IsNegative(value))
        {
            throw new NotSupportedException(
                $"{nameof(LeanAstEncoder)} cannot encode Decimal128 negative zero; " +
                "Lean Int has no signed-zero value, so normalizing it to 0 would change the modeled program.");
        }

        var text = value.ToString("F0", CultureInfo.InvariantCulture);
        if (text != display)
        {
            // The invariant rendering is the observation channel the differential
            // corpora compare (SemanticExplorerHarness.Neutral), so it — not a
            // quantum probe — decides encodability: `1e100` renders as its plain
            // digits and encodes, `1.0` renders its quantum and is refused.
            throw new NotSupportedException(
                $"{nameof(LeanAstEncoder)} cannot encode the quantum-bearing integral number '{display}'; " +
                $"the Lean core models Int and would observe '{text}', while the Decimal128 runtime keeps the " +
                "quantum in its output. Quantum is Decimal128-only numeric-tier behavior (never given a " +
                "fabricated Lean encoding), so the case must be excluded explicitly with a LeanExclusionReason.");
        }

        return text.StartsWith('-') ? $"({text})" : text;
    }

    /// <summary>
    /// The one declaration rule compares a number written in a declaration by its stored Decimal128 representation, all
    /// 128 bits (<see cref="WrittenDeclarations.SameLiteralRepresentation"/>), while Lean's <c>aliasTargetsAgree</c> compares
    /// printed <c>.num</c> literals, and an <c>Int</c> has one representation per value. So in these positions the
    /// encoder prints only the representation the number's own digits parse to (<c>1000</c>, never <c>1e3</c> or
    /// <c>10e2</c>; <c>0</c>, never <c>0e5</c>): on those the two comparisons agree. Any other representation is refused,
    /// never normalized, because two literals C# keeps apart would print alike. Every number outside the Lean Int model
    /// (a fraction, a quantum, negative zero, a NaN or an infinity) is already refused by <see cref="EncodeNumber"/> when
    /// the target is encoded. A block written in a target is compared by its declaration
    /// (<c>Expr.writtenTargetView</c>), so its body is not visited here: the numbers in it keep the ordinary
    /// encoding unless its own declaration has copies. The output rows and own <c>open</c> targets of a copied
    /// declaration use the same traversal. The exposure-literal encoding prints all 128 bits and is not checked.
    /// C#-only coverage: <c>AliasDeclarationConflictAdmissionTests</c>, <c>DeclarationAdmissionTests</c>.
    /// </summary>
    private static void RequireParsedLiteralRepresentations(Expr written, string position = "in an alias target or an alias's own open target")
    {
        var pending = new Stack<Expr>();
        var visited = new HashSet<Expr>(ReferenceEqualityComparer.Instance);
        pending.Push(written);
        while (pending.TryPop(out var expr))
        {
            if (!visited.Add(expr))
                continue;
            if (expr is Expr.Num(var value))
            {
                RequireParsedRepresentation(value, position, ".num");
                continue;
            }

            // The children WrittenDeclarations.SameWritten compares.
            IEnumerable<Expr> children = expr switch
            {
                Expr.Num or Expr.StringLiteral or Expr.BoolLiteral or Expr.EmptySequence or Expr.Resolve or Expr.Param
                    or Expr.NativeCall or Expr.AlgorithmExpr => [],
                Expr.Capture capture => capture.Body,
                Expr.ListLiteral list => list.Items,
                Expr.SequenceSpread spread => [spread.Operand],
                Expr.Unary unary => [unary.Operand],
                Expr.Binary binary => [binary.Left, binary.Right],
                Expr.Comparison comparison => [comparison.First, .. comparison.Links.Select(static link => link.Operand)],
                Expr.Index index => [index.Target, .. index.Selectors],
                Expr.SequenceConstruct join => [join.Left, join.Right],
                Expr.DotCall dot => [dot.Target, dot.EffectiveLexicalFallback, .. dot.Args ?? OutputBundle.Empty],
                Expr.Call call => [call.Function, .. call.Args],
                Expr.Grace grace => [grace.Inner],
            };
            foreach (var child in children)
                pending.Push(child);
        }
    }

    /// <summary>
    /// The one declaration rule (<see cref="WrittenDeclarations"/>) compares a clause family's branch patterns, and so
    /// each literal number in them, by its stored Decimal128 representation
    /// (<see cref="WrittenDeclarations.SameLiteralRepresentation"/>), while Lean's <c>branchListsAgree</c>
    /// compares the printed patterns, in which an <c>Int</c> has one representation per value. So in a branch pattern, at
    /// any depth of its sequence and list patterns, the encoder prints only the representation a number's own digits
    /// parse to, as in an alias's target (<see cref="RequireParsedLiteralRepresentations"/>), and refuses any other, never
    /// normalizing it. Every number outside the Lean Int model is already refused when the pattern is encoded. The
    /// static pattern encoding (<see cref="EncodePattern"/>), which prints a head outside any algorithm, and the
    /// exposure-literal encoding, which prints all 128 bits, are not checked.
    /// </summary>
    private static void RequireParsedPatternRepresentations(Pattern pattern)
    {
        var pending = new Stack<Pattern>();
        pending.Push(pattern);
        while (pending.TryPop(out var next))
        {
            switch (next)
            {
                case Pattern.LitInt(var value):
                    RequireParsedRepresentation(value, "in a clause family's literal pattern", ".litInt");
                    break;
                case Pattern.SequenceValue(var items):
                    foreach (var item in items)
                        pending.Push(item);
                    break;
                case Pattern.ListValue(var items):
                    foreach (var item in items)
                        pending.Push(item);
                    break;
            }
        }
    }

    private static void RequireParsedRepresentation(Decimal128 value, string position, string leanLiteral)
    {
        // The evaluator encoding's own refusals come first: this number is an Int Lean can print.
        EncodeNumber(value);
        var digits = value.ToString("F0", CultureInfo.InvariantCulture);
        var parsed = Decimal128.Parse(digits, NumberStyles.AllowLeadingSign, CultureInfo.InvariantCulture);
        if (WrittenDeclarations.SameLiteralRepresentation(value, parsed))
            return;
        static string Bits(Decimal128 number)
            => System.Runtime.CompilerServices.Unsafe.BitCast<Decimal128, UInt128>(number).ToString("X32", CultureInfo.InvariantCulture);
        throw new NotSupportedException(
            $"{nameof(LeanAstEncoder)} cannot encode the number {digits} stored as 0x{Bits(value)} {position}: " +
            "the one declaration rule compares a written literal by its stored Decimal128 representation, and the " +
            $"Lean literal {leanLiteral} {digits} would also stand for 0x{Bits(parsed)}, the representation its digits parse to. " +
            "Only that representation is encoded here; any other is C#-only coverage (DeclarationAdmissionTests).");
    }

    private static string EncodeLiteralNumber(Decimal128 value, bool exposureLiterals)
        => exposureLiterals
            ? System.Runtime.CompilerServices.Unsafe.BitCast<Decimal128, UInt128>(value).ToString(CultureInfo.InvariantCulture)
            : EncodeNumber(value);

    private static string EncodeLiteralString(string value, bool exposureLiterals)
        => exposureLiterals
            ? Quote(string.Concat(value.Select(ch => ((int)ch).ToString("X4", CultureInfo.InvariantCulture))))
            : Quote(value);

    private static string EncodeEmptySequence(int depth)
    {
        if (depth < 0)
        {
            throw new NotSupportedException(
                $"{nameof(LeanAstEncoder)} cannot encode EmptySequence depth {depth}; " +
                "the Lean field is Nat, so a negative host-built value has no faithful constructor spelling.");
        }

        return $"(.emptySequence {depth})";
    }

    /// <summary>
    /// Lean string-literal spelling for names and string values. Backslash and
    /// quote are escaped, and a line feed and a tab take Lean's <c>\n</c> / <c>\t</c>
    /// (a written literal can hold a raw tab, a host-built value either); every other
    /// control character has no reviewed spelling here and is refused. Also the
    /// spelling of the expected neutral text embedded in a generated <c>#guard</c>.
    /// </summary>
    internal static string Quote(string value)
    {
        var builder = new StringBuilder(value.Length + 2);
        builder.Append('"');
        for (var i = 0; i < value.Length; i++)
        {
            var ch = value[i];
            if (ch == '\n')
            {
                builder.Append("\\n");
                continue;
            }

            if (ch == '\t')
            {
                builder.Append("\\t");
                continue;
            }

            if (char.IsControl(ch))
            {
                throw new NotSupportedException(
                    $"{nameof(LeanAstEncoder)} cannot encode the control character U+{(int)ch:X4} " +
                    "inside a Lean string literal; add an explicit escape deliberately if a case needs it.");
            }

            if (char.IsHighSurrogate(ch))
            {
                if (i + 1 >= value.Length || !char.IsLowSurrogate(value[i + 1]))
                {
                    throw new NotSupportedException(
                        $"{nameof(LeanAstEncoder)} cannot encode the unpaired high surrogate U+{(int)ch:X4}; " +
                        "Lean strings contain Unicode scalar values, so invalid UTF-16 cannot be preserved.");
                }

                builder.Append(ch);
                builder.Append(value[++i]);
                continue;
            }

            if (char.IsLowSurrogate(ch))
            {
                throw new NotSupportedException(
                    $"{nameof(LeanAstEncoder)} cannot encode the unpaired low surrogate U+{(int)ch:X4}; " +
                    "Lean strings contain Unicode scalar values, so invalid UTF-16 cannot be preserved.");
            }

            if (ch is '"' or '\\')
                builder.Append('\\');
            builder.Append(ch);
        }

        builder.Append('"');
        return builder.ToString();
    }

    private static string EncodeList<T>(IReadOnlyList<T> items, Func<T, string> encode)
    {
        if (items.Count == 0)
            return string.Empty;

        var builder = new StringBuilder();
        for (var i = 0; i < items.Count; i++)
        {
            if (i > 0)
                builder.Append(", ");
            builder.Append(encode(items[i]));
        }

        return builder.ToString();
    }
}
