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
/// (<see cref="Algorithm.DeferredRegion"/>), whose body is unknown until it is materialized, is no occurrence of it at
/// admission.</para>
/// <para><b>A body that joins the program after admission</b> (a deferred branch's materialization, B2c; owner decisions
/// of 2026-12-09, option 1, and of 2026-12-11, review-log item 6(c), option (b)) is held to the same rule where it joins.
/// Its front-end run identifies its elaborations as the program's admission run identified the program's
/// (<see cref="FrontEndElaborations"/>, sharing <see cref="MaterializedElaborations"/> with the provisional views of the
/// program's deferred branches and with its other materializations), so a block that the body's binding region, or the
/// module it loaded, elaborated differently holds an identity of its own, and so does the view's form of a block that
/// loading changes; and the run that selects the branch compares
/// the body with the occurrences it admitted, with every body that joined it before and, where the program holds a copy
/// of one of the branch's blocks, that copy with the form its identity names (<see cref="JoiningBodies"/>), with
/// admission's messages and rank order, before evaluating it.</para>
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
    internal readonly record struct Occurrence(Algorithm Algorithm, IReadOnlyList<Expr> Opens, IReadOnlyList<Property> Properties)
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
    /// and keeps its one identity (<see cref="FrontEndElaborations"/>). A deferred placeholder
    /// (<see cref="Algorithm.DeferredRegion"/>) is no occurrence here either, and the raw body it defers is not read: a
    /// change that a branch's body holds is compared when a run selects the branch (<see cref="JoiningBodies"/>).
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
    /// <b>THE HOST'S WRITTEN FORMS THAT A DEFERRED BRANCH'S RAW BODY IS LATER COMPARED WITH</b> (B2c; owner decisions of
    /// 2026-12-09, option 1, and 2026-12-10, option B-2). A host can hold one declaration in two written forms of which
    /// one lies in a branch the loader deferred: a changed copy of a deferred branch's body, or of a block that body
    /// writes, at a position the loader loads eagerly. Admission cannot refuse it, because it reads no raw body of a
    /// branch no run selected, and the elaborated occurrences need not show it, because an elaboration that changed what
    /// its source wrote holds an identity of its own (<see cref="FrontEndElaborations"/>). So the program keeps, for the
    /// run that selects the branch, the FIRST WRITTEN OCCURRENCE of each declaration identity in the eager part of the
    /// tree the loader received, in admission order: every node of that tree outside the raw bodies the loader deferred,
    /// which the walk does not enter. A selected branch's raw body is then compared with them, and with the raw bodies
    /// of the branches the run selected before (<see cref="JoiningBodies.Join"/>). Raw forms are compared with raw forms
    /// only: the loader's copy of a body differs from the body as written (it resolved the directives), so a body a host
    /// shares between a deferred branch and an eagerly loaded position is one written form.
    /// <para><b>Who has one.</b> A program whose loader deferred a branch and whose admission met one declaration
    /// identity in two algorithms, or carried by a deferred placeholder and another algorithm
    /// (<see cref="StaticStructureOperation.RepeatsDeclarations"/>, <see cref="StaticStructureOperation.RepeatsDeferredDeclarations"/>;
    /// the admission walk reads a placeholder's provisional content, which shares the raw body's blocks). A parsed
    /// program holds every declaration once, so it has none, and a run of it, or of a host's edit of it, reads a raw body
    /// only for the program's copy of a block that the materialization changed (<see cref="JoiningBodies"/>).</para>
    /// <para><b>Retained, and its bound.</b> One entry per declaration identity of the eager part of the tree as written,
    /// each naming a node of that tree, for the elaborated tree's lifetime (published with the program's module units:
    /// <see cref="ModuleUnitRegistry.WrittenForms"/>). Building it is one walk of the admitted tree, which finds the
    /// deferred raw bodies by their placeholders, and one of the tree as written; it compares nothing.</para>
    /// </summary>
    internal sealed class WrittenForms
    {
        private WrittenForms(ScanState first) => First = first;

        /// <summary>The written forms of <paramref name="writtenRoot"/>, the tree the loader received, whose loaded form is <paramref name="admittedRoot"/>.</summary>
        internal static WrittenForms Of(Algorithm writtenRoot, Algorithm admittedRoot, CancellationToken cancellationToken = default)
        {
            var work = CancellableWork(cancellationToken);
            // The raw bodies the loader deferred, by their placeholders in the loaded tree: the walk enters no placeholder.
            var placeholders = new List<Algorithm>();
            var facts = default(ScanFacts);
            Walk(admittedRoot, ScanState.FirstOccurrencesOnly(), new HashSet<object>(ReferenceEqualityComparer.Instance), work,
                levelNames: null, visitedJournal: null, ref facts, placeholders);
            var first = ScanState.FirstOccurrencesOnly();
            Walk(writtenRoot, first, new HashSet<object>(ReferenceEqualityComparer.Instance), work, levelNames: null,
                visitedJournal: null, ref facts, skipped: RawBodiesOf(placeholders));
            return new(first);
        }

        /// <summary>The entries retained (test-observable; never a decision input).</summary>
        internal int RetainedEntries => First.HeldCount;

        // The first written occurrence of each identity: read as the fallback of a run's raw-body comparison.
        internal ScanState First { get; }
    }

    /// <summary>
    /// <b>THE ONE DECLARATION RULE FOR A BODY THAT JOINS A RUN'S PROGRAM AFTER ADMISSION</b> (owner decisions of
    /// 2026-12-09, option 1, and 2026-12-10, option B-2): a deferred branch's materialized body (B2c), which admission
    /// could not compare because only its placeholder existed then. ONE run's comparison, held by the run's
    /// deferred-body admission (<see cref="Evaluation.DeferredBodyAdmission"/>): it holds every occurrence of the admitted
    /// program, in admission order (<see cref="FindFirstConflict"/>), and every body it admitted, in the order they
    /// joined, and a joining body is THE SAME COMPARISON continued over the body's occurrences
    /// (<see cref="Join"/>): its first conflict is the one admission would report for the program with the body joined
    /// after it — the same reference (the first occurrence of the identity), the same field, the same rank order — and
    /// the run reports it as admission does (<see cref="Evaluator.DeclarationConflictError"/>).
    /// <para><b>Every run compares</b>, the run of a parsed program included: the comparison reads the program the run
    /// admitted, as it is when the run admits it, so a host's edit of a parsed tree in place is judged like a copy of
    /// that tree. No fact of the program's elaboration stands in for the walk.</para>
    /// <para><b>The body as the host wrote it.</b> For a program that keeps its written forms (<see cref="WrittenForms"/>)
    /// the joining branch's RAW body is compared too, with the first written occurrence of each identity it holds in the
    /// eager part of the tree as written and in the raw bodies of the branches this run selected before. This is where a
    /// host's change of a declaration that a deferred branch holds is refused: the elaborated bodies need not show it,
    /// since an elaboration that changed what its source wrote holds an identity of its own. A raw body is read only
    /// when a run selects its branch, and the walk does not enter the raw bodies of the branches the materialized body
    /// defers again. Of the two comparisons the conflict of the lower rank is reported, the written one first.</para>
    /// <para><b>A host's copy of a block of the branch</b> (owner decision of 2026-12-11, review-log item 6(c), option
    /// (b)). A host reaches the blocks of a deferred branch only through its placeholder, whose content is the branch's
    /// PROVISIONAL VIEW, and a copy of a block keeps the block's identity. Where the view, the materialization or loading
    /// changed the block (a block of the view that writes a <c>load</c> directive of its own: owner decision of
    /// 2026-12-17, option (b)), the two hold different identities (<see cref="FrontEndElaborations"/>), so the joined body
    /// does not hold the copy's. The copy is then held to the form ITS OWN identity names, when a body that holds a block of the
    /// same written declaration joins: a copy under an elaboration identity to the block of the view
    /// (<see cref="ViewedElaborations"/>), and a copy under the written identity to the block as the branch's raw body
    /// writes it. An unchanged copy agrees, joins and runs as the elaboration it is; a changed one is a second form of
    /// its identity and is refused like any other conflict, at the selection that joins the block. A block inside a
    /// branch the joined body defers again is in no body yet, so its copies are compared when a run selects that branch.
    /// A program that keeps its written forms has the raw body compared with those instead, as above: there the loader's
    /// copy of the block, whose directives are resolved, can stand in the program under the written identity.</para>
    /// <para><b>Retained, and its bound.</b> The first occurrence of each identity the program and the joined bodies
    /// hold, and the nodes the walks visited: one table entry per distinct declaration identity and one per distinct
    /// node of the admitted program, of the bodies joined so far and, with written forms, of their raw bodies. For a
    /// program that holds elaboration identities, one reference per identity copied from a view. Released with the run: nothing
    /// outlives the run, and nothing is built for a run that joins no body.</para>
    /// <para><b>Work.</b> The program is walked once, when the first body joins; a body walks only the nodes no earlier
    /// walk of the run visited (a module view every body splices is walked once, and so is a raw body two branches
    /// share), and each new occurrence is compared once with the first occurrence of its identity under one
    /// <see cref="WrittenAgreement"/>: near-linear in the program and the bodies, however many join. A program that holds
    /// no elaboration identity reads no provisional block. Otherwise the run reads the identified blocks recorded on each
    /// region once, without entering any placeholder. It walks a raw body for a copy only when the program holds the
    /// written identity of a block the joined body holds another elaboration of. The walks observe the run's token like
    /// admission's scan.</para>
    /// </summary>
    internal sealed class JoiningBodies
    {
        // The admitted program's occurrences, and those of the bodies that joined it: an identity the program holds is held
        // there alone.
        private readonly ScanState _program;
        private readonly ScanState _state;
        private readonly HashSet<object> _visited;
        private readonly ValidationWork? _work;
        private readonly FrontEndTraversalObservations? _observations;
        // The raw bodies of the branches that joined, as the host wrote them (built when the first one is compared).
        private ScanState? _writtenState;
        private HashSet<object>? _writtenVisited;
        // The elaborations of the provisional views that the program holds too; null when it holds no elaboration identity.
        private ViewedElaborations? _viewed;

        private JoiningBodies(ValidationWork? work, FrontEndTraversalObservations? observations, int nodeCountHint)
        {
            _work = work;
            _observations = observations;
            _program = new ScanState(work, conflicting: null);
            _state = new ScanState(work, conflicting: null) { Fallback = _program };
            _visited = new HashSet<object>(nodeCountHint, ReferenceEqualityComparer.Instance);
        }

        /// <summary>
        /// The comparison of a run whose admitted program is <paramref name="admittedProgram"/>, holding its occurrences.
        /// <paramref name="observations"/> counts the nodes its walks visit (test-observable; never a decision input).
        /// </summary>
        internal static JoiningBodies Of(object admittedProgram, ValidationWork? work,
            FrontEndTraversalObservations? observations = null, int nodeCountHint = 0)
        {
            var bodies = new JoiningBodies(work, observations, nodeCountHint);
            var facts = default(ScanFacts);
            var placeholders = new List<Algorithm>();
            // The admitted program holds the rule (admission refused it otherwise), so this walk reports nothing.
            Walk(admittedProgram, bodies._program, bodies._visited, work, levelNames: null, visitedJournal: null, ref facts, placeholders);
            bodies._program.Reported = null;
            observations?.RecordJoiningBodyNodes(bodies._visited.Count);
            observations?.RecordJoiningBodyOccurrenceComparisons(bodies._program.Comparisons);
            // Only a program that holds an elaboration identity can hold a copy of a block that a provisional view identified.
            if (bodies._program.HoldsElaborations)
            {
                bodies._viewed = new(bodies._program);
                bodies.ReadViews(placeholders);
            }

            return bodies;
        }

        // What the last body that joined added, until the next one joins: the caller takes it back when the run refuses
        // that body for a later reason (TakeBackLastJoin).
        private Journals? _last;

        private sealed class Journals
        {
            public readonly List<DeclarationIdentity> Held = [];
            public readonly List<object> Visited = [];
            public List<DeclarationIdentity>? WrittenHeld;
            public List<object>? WrittenVisited;
            // The copies this body's blocks were asked for (ViewedElaborations.Take).
            public List<List<DeclarationIdentity>>? Copies;
        }

        /// <summary>
        /// The first conflict of <paramref name="body"/> with the occurrences held so far, or null, and then the body's
        /// occurrences are held for every later body; the program's copies of the body's blocks are compared with the
        /// forms their own identities name (see the class). <paramref name="rawBody"/> is the body as the host wrote it.
        /// With <paramref name="written"/>, the written forms of the body's program, it is compared alike with the
        /// program's written forms and the raw bodies that joined before. Without it, the raw body is the form that the
        /// written identities of the body's blocks name. A refused body is taken back: nothing of it is held.
        /// </summary>
        internal PreEvaluationAstViolation.DeclarationConflict? Join(Algorithm body, Algorithm? rawBody = null, WrittenForms? written = null)
        {
            var journals = new Journals();
            var facts = default(ScanFacts);
            var comparisons = _state.Comparisons + (_writtenState?.Comparisons ?? 0);
            _last = null;
            // The branches this body defers again: nothing of them is compared until a run selects them.
            var deferredAgain = new List<Algorithm>();
            PreEvaluationAstViolation.DeclarationConflict? conflict;
            int nodes;
            _state.Journal = journals.Held;
            try
            {
                Walk(body, _state, _visited, _work, levelNames: null, journals.Visited, ref facts, deferredAgain);
                nodes = journals.Visited.Count + CompareCopies(journals, written is null ? rawBody : null, deferredAgain, ref facts);
                conflict = _state.Reported;
            }
            finally
            {
                _state.Journal = null;
                _state.Reported = null;
            }

            if (written is not null && rawBody is not null)
            {
                var state = _writtenState ??= new ScanState(_work, conflicting: null);
                state.Fallback = written.First;
                _writtenVisited ??= new HashSet<object>(ReferenceEqualityComparer.Instance);
                (journals.WrittenHeld, journals.WrittenVisited) = ([], []);
                state.Journal = journals.WrittenHeld;
                try
                {
                    var writtenConflict = Walk(rawBody, state, _writtenVisited, _work, levelNames: null,
                        journals.WrittenVisited, ref facts, skipped: RawBodiesOf(deferredAgain));
                    // Admission's rank order over both comparisons; the host's written forms first.
                    if (writtenConflict is not null && (conflict is null || Rank(writtenConflict.Field) <= Rank(conflict.Field)))
                        conflict = writtenConflict;
                }
                finally
                {
                    state.Journal = null;
                    state.Reported = null;
                }

                nodes += journals.WrittenVisited.Count;
            }

            _observations?.RecordJoiningBodyCompared();
            _observations?.RecordJoiningBodyNodes(nodes);
            _observations?.RecordJoiningBodyOccurrenceComparisons(
                _state.Comparisons + (_writtenState?.Comparisons ?? 0) - comparisons);
            if (conflict is null)
            {
                _last = journals;
                ReadViews(deferredAgain);
                return null;
            }

            Forget(journals);
            return conflict;
        }

        // Holds the program's copies of the blocks a joining body holds against the forms the copies' own identities name,
        // in the body's order and after the body's own conflicts of the same rank: a copy of a block that a provisional view
        // changed against that block, and, with `rawBody`, a copy under the written identity of a block this body holds
        // another elaboration of against the block as the raw body writes it. Returns the nodes walked for it.
        private int CompareCopies(Journals journals, Algorithm? rawBody, List<Algorithm> deferredAgain, ref ScanFacts facts)
        {
            ScanState? raw = null;
            var rawNodes = 0;
            foreach (var node in journals.Visited)
            {
                _work?.Step();
                // Nothing outranks a differing alias target.
                if (_state.Reported is { } reported && Rank(reported.Field) == 0)
                    break;
                if (node is not Algorithm { DeferredRegion: null, Declaration: { } declaration })
                    continue;

                if (_viewed?.Take(declaration.Written) is { } copies)
                {
                    (journals.Copies ??= []).Add(copies);
                    foreach (var copy in copies)
                    {
                        _work?.Step();
                        // The body walk already compared a materialization that agrees with the view.
                        if (!ReferenceEquals(copy, declaration))
                            _state.Hold(copy, _viewed.Block(copy), ref facts);
                    }
                }

                if (rawBody is null || !declaration.IsElaboration || !_program.Holds(declaration.Written))
                    continue;
                if (raw is null)
                {
                    var visited = new HashSet<object>(ReferenceEqualityComparer.Instance);
                    Walk(rawBody, raw = ScanState.FirstOccurrencesOnly(), visited, _work, levelNames: null, visitedJournal: null,
                        ref facts, skipped: RawBodiesOf(deferredAgain));
                    rawNodes = visited.Count;
                }

                if (raw.TryGetFirst(declaration.Written, out var block))
                    _state.Hold(declaration.Written, block, ref facts);
            }

            return rawNodes;
        }

        // Reads the regions' records of identified blocks, for a program that can hold copies of those blocks.
        private void ReadViews(List<Algorithm> placeholders)
        {
            if (_viewed is null || placeholders.Count == 0)
                return;
            var nodes = _viewed.Read(placeholders, _work);
            _observations?.RecordJoiningBodyNodes(nodes);
        }

        /// <summary>Takes back the body that joined last: the run refused it for a later reason, so it never joins.</summary>
        internal void TakeBackLastJoin()
        {
            if (_last is null)
                return;
            Forget(_last);
            _last = null;
        }

        private void Forget(Journals journals)
        {
            _state.Forget(journals.Held);
            foreach (var node in journals.Visited)
                _visited.Remove(node);
            if (journals.Copies is { } copies)
                _viewed!.PutBack(copies);
            if (journals.WrittenHeld is null)
                return;
            _writtenState!.Forget(journals.WrittenHeld);
            foreach (var node in journals.WrittenVisited!)
                _writtenVisited!.Remove(node);
        }

        /// <summary>
        /// <b>THE ELABORATIONS OF THE PROVISIONAL VIEWS THAT THE PROGRAM HOLDS TOO.</b> For each elaboration identity that
        /// the admitted program holds (<paramref name="program"/>, its occurrences), the block that a provisional view
        /// holds under it: what a host's copy of that block is held to. Each region records those blocks before a host
        /// can edit or replace the placeholder's content (<see cref="DeferredModuleRegion.ProvisionalBlocks"/>).
        /// The copies wait by WRITTEN declaration until a body that holds a
        /// block of that declaration joins (<see cref="Take"/>). Built only for a program that holds an elaboration
        /// identity.
        /// </summary>
        private sealed class ViewedElaborations(ScanState program)
        {
            private readonly Dictionary<DeclarationIdentity, Algorithm> _blocks = [];
            private readonly HashSet<DeferredModuleRegion> _visited = new(ReferenceEqualityComparer.Instance);
            private readonly Dictionary<DeclarationIdentity, List<DeclarationIdentity>> _waiting = [];

            /// <summary>Indexes the identified blocks held by this program. Returns the number of records read.</summary>
            internal int Read(List<Algorithm> placeholders, ValidationWork? work)
            {
                var records = 0;
                foreach (var placeholder in placeholders)
                {
                    work?.Step();
                    var region = placeholder.DeferredRegion!;
                    if (!_visited.Add(region))
                        continue;
                    foreach (var block in region.ProvisionalBlocks)
                    {
                        work?.Step();
                        records++;
                        var declaration = block.Declaration!;
                        if (!program.Holds(declaration) || !_blocks.TryAdd(declaration, block))
                            continue;
                        if (!_waiting.TryGetValue(declaration.Written, out var copies))
                            _waiting.Add(declaration.Written, copies = []);
                        copies.Add(declaration);
                    }
                }
                return records;
            }

            /// <summary>The block a view holds under <paramref name="elaboration"/>, which <see cref="Take"/> returned.</summary>
            internal Occurrence Block(DeclarationIdentity elaboration)
                => new(_blocks[elaboration]);

            /// <summary>
            /// Takes the identities of the program's copies that wait for <paramref name="written"/>, for the comparison that
            /// a joining body's block of that declaration asks for; null when none waits. A copy is compared once: what is
            /// taken waits again only when the body that asked is taken back (<see cref="PutBack"/>).
            /// </summary>
            internal List<DeclarationIdentity>? Take(DeclarationIdentity written)
                => _waiting.Remove(written, out var copies) ? copies : null;

            internal void PutBack(List<List<DeclarationIdentity>> taken)
            {
                foreach (var copies in taken)
                {
                    // The views of the body that is taken back can have added other copies of the same declaration.
                    if (_waiting.TryGetValue(copies[0].Written, out var waiting))
                        waiting.AddRange(copies);
                    else
                        _waiting.Add(copies[0].Written, copies);
                }
            }
        }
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
        return sharesBodies || facts.RepeatsDeclaration || facts.HoldsHostScope ? new(conflicting, cancellationToken: cancellationToken) : null;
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
    /// 2 another algorithm's own declarations; 3 its own <c>open</c> targets; 4 its kind, parameters, output rows or
    /// branches. Lean: <c>DeclarationField.rank</c>, whose internal operation rule runs between ranks 2 and 3.
    /// </summary>
    internal static int Rank(DeclarationField field) => field switch
    {
        DeclarationField.AliasTarget => 0,
        DeclarationField.AliasKind or DeclarationField.AliasOpens or DeclarationField.AliasDeclarations => 1,
        DeclarationField.Declarations => 2,
        DeclarationField.Opens => 3,
        _ => 4,
    };

    // What one walk saw beside its conflicts. `SomeLevelRepeatsName`: a visited level declares one name twice (asked only
    // with a verdict table). `RepeatsDeclaration`: two distinct algorithms carry one declaration identity. `HoldsHostScope`:
    // an algorithm has a host-supplied parent scope.
    internal struct ScanFacts
    {
        public bool SomeLevelRepeatsName;
        public bool RepeatsDeclaration;
        public bool HoldsHostScope;
    }

    // The state of one walk: the reference of each identity, and the conflict to report so far. A journal, while one is
    // kept, lists the identities first held since it began, so that a body the rule refuses can be taken back
    // (JoiningBodies). A state that keeps first occurrences only compares nothing (WrittenForms). A fallback is another
    // state whose references this one reads for an identity it holds no reference of: the admitted program, under the
    // bodies a run joined, and the program's written forms, under their raw bodies.
    internal sealed class ScanState(ValidationWork? work, HashSet<DeclarationIdentity>? conflicting, bool firstOccurrencesOnly = false)
    {
        private readonly Dictionary<DeclarationIdentity, Occurrence> _first = [];
        private WrittenAgreement? _agreement;

        internal static ScanState FirstOccurrencesOnly() => new(work: null, conflicting: null, firstOccurrencesOnly: true);

        internal ScanState? Fallback { get; set; }

        internal int HeldCount => _first.Count;

        // Whether this state itself, its fallback aside, held an elaboration identity.
        internal bool HoldsElaborations { get; private set; }

        internal bool Holds(DeclarationIdentity declaration) => _first.ContainsKey(declaration);

        // The reference of an identity this state itself holds.
        internal bool TryGetFirst(DeclarationIdentity declaration, out Occurrence first) => _first.TryGetValue(declaration, out first);

        internal PreEvaluationAstViolation.DeclarationConflict? Reported { get; set; }

        internal List<DeclarationIdentity>? Journal { get; set; }

        // The occurrences compared with the reference of their identity so far (test-observable through
        // JoiningBodies; never a decision input).
        internal long Comparisons { get; private set; }

        // Holds one occurrence against the reference of its identity. True when the reported conflict is final:
        // nothing outranks a differing alias target.
        internal bool Hold(DeclarationIdentity declaration, in Occurrence occurrence, ref ScanFacts facts)
        {
            if (!_first.TryGetValue(declaration, out var reference)
                && !(Fallback is { } fallback && fallback._first.TryGetValue(declaration, out reference)))
            {
                _first.Add(declaration, occurrence);
                HoldsElaborations |= declaration.IsElaboration;
                Journal?.Add(declaration);
                return false;
            }

            if (!ReferenceEquals(reference.Algorithm, occurrence.Algorithm))
                facts.RepeatsDeclaration = true;
            if (firstOccurrencesOnly || conflicting?.Contains(declaration) == true)
                return false;
            Comparisons++;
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

        // Takes back the identities a journal recorded: they are held by no reference any more.
        internal void Forget(List<DeclarationIdentity> journal)
        {
            foreach (var declaration in journal)
                _first.Remove(declaration);
        }
    }

    // THE ONE WALK of the rule. Without `conflicting` it returns the conflict to report. With it, it records every
    // conflicting declaration instead and returns null. With `levelNames` it also asks every level it visits whether it
    // repeats a name. A deferred placeholder is no occurrence, and the raw body it defers is never entered.
    private static PreEvaluationAstViolation.DeclarationConflict? Scan(
        Expr root, ValidationWork? work, int nodeCountHint, HashSet<DeclarationIdentity>? conflicting,
        Evaluation.PropertyBindingIndexCache? levelNames, out ScanFacts facts)
    {
        facts = default;
        return Walk(root, new ScanState(work, conflicting), new HashSet<object>(nodeCountHint, ReferenceEqualityComparer.Instance),
            work, levelNames, visitedJournal: null, ref facts);
    }

    // The raw bodies the loader deferred, by their placeholders: a walk of a tree as written passes over them.
    private static HashSet<object> RawBodiesOf(List<Algorithm> placeholders)
    {
        var rawBodies = new HashSet<object>(placeholders.Count, ReferenceEqualityComparer.Instance);
        foreach (var placeholder in placeholders)
            rawBodies.Add(placeholder.DeferredRegion!.RawBody);
        return rawBodies;
    }

    // The walk of `Scan` from `root` over every node not yet in `visited`, holding what it meets in `state`; a
    // `visitedJournal` lists the nodes it added to `visited`. `placeholders` receives every deferred placeholder the walk
    // meets and does not enter, and a node in `skipped` is not visited: the walk of a tree as written passes over the raw
    // bodies the loader deferred (WrittenForms, JoiningBodies.Join).
    private static PreEvaluationAstViolation.DeclarationConflict? Walk(
        object root, ScanState state, HashSet<object> visited, ValidationWork? work,
        Evaluation.PropertyBindingIndexCache? levelNames, List<object>? visitedJournal,
        ref ScanFacts facts, List<Algorithm>? placeholders = null, HashSet<object>? skipped = null)
    {
        var nameWork = new DuplicateScanWork(work?.CancellationToken ?? default);
        var pending = new Stack<object>();
        pending.Push(root);
        while (pending.TryPop(out var node))
        {
            work?.Step();
            if (skipped?.Contains(node) == true || !visited.Add(node))
                continue;
            visitedJournal?.Add(node);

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
                    {
                        placeholders?.Add(algorithm);
                        break;
                    }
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

    // ── Fingerprints ───────────────────────────────────────────────────────────────────────────────

    /// <summary>
    /// A FINGERPRINT of a written declaration: a number that two algorithms share whenever they are one written
    /// declaration (<see cref="Same"/>). It is an INDEX KEY and never an answer: two algorithms with one fingerprint
    /// are still compared, so a collision costs a comparison and decides nothing
    /// (<see cref="ElaborationClasses"/>).
    /// <para><b>THE ONE CONSTRAINT.</b> The fingerprint reads ONLY what the comparison compares, as the comparison
    /// compares it: an alias's target and kind, the parameter patterns and rows of an algorithm with output rows, a
    /// family's branches, the own <c>open</c> targets and the own declarations (<see cref="Compare"/>); an expression
    /// by its variant, its own fields and its parts (<see cref="SameWritten"/>); a number by its stored
    /// representation; a block, a branch body and a declared algorithm by their declaration identity and the scope
    /// they are pre-wired under (<see cref="SameBlock"/>); a member by its name, visibility, exposure and, when it
    /// captures, its required names and normalized owner depths (<see cref="SameMember"/>). Reading anything the
    /// comparison ignores (a span, a front-end mark, the algorithm's own identity or parent, the storage of a list)
    /// would give two fingerprints to one written declaration, and the identity tables would then keep two identities
    /// for it. Reading less is harmless. A change to the comparison changes this with it; every expression and
    /// pattern variant is named here with no catch-all arm, so a new variant does not compile until it is placed in
    /// both.</para>
    /// <para><b>Work.</b> Each distinct expression and pattern node is read once per instance, however the graph
    /// shares it (a reference-identity memo; an explicit stack, no recursion), so a fingerprint is linear in the
    /// distinct nodes and edges it reaches, and a second algorithm that shares rows with the first reads only what is
    /// new. <paramref name="work"/> is the asker's cancellation countdown. The numbers are comparable between
    /// instances of one process and mean nothing outside it.</para>
    /// </summary>
    internal sealed class Fingerprints(ValidationWork? work)
    {
        private const int Unopened = -1;

        private Dictionary<object, int>? _known;
        // A node to read, or an opened one with its own fields' number and where its parts start in `_parts`.
        private Stack<(object Node, int Own, int FirstPart)>? _pending;
        private List<object>? _parts;

        /// <summary>The cancellation countdown the fingerprints and the comparisons of their asker share.</summary>
        internal ValidationWork? Work => work;

        /// <summary>The fingerprint of <paramref name="algorithm"/>'s written declaration.</summary>
        internal int Of(Algorithm algorithm)
        {
            var body = algorithm switch
            {
                Algorithm.Alias alias => HashCode.Combine(1, Node(alias.Target), alias.IsReference),
                Algorithm.User user => HashCode.Combine(2, Nodes(user.ParameterPatterns), Nodes(user.Output)),
                Algorithm.Conditional family => HashCode.Combine(3, Branches(family.Branches)),
                // Never an occurrence of a declaration: it is its builtin.
                Algorithm.Builtin builtin => HashCode.Combine(4, builtin.Id),
            };
            return HashCode.Combine(body, Nodes(algorithm.Opens), Members(algorithm.Properties));
        }

        private int Nodes<T>(IReadOnlyList<T> nodes) where T : class
        {
            var hash = new HashCode();
            for (var index = 0; index < nodes.Count; index++)
            {
                work?.Step();
                hash.Add(Node(nodes[index]));
            }
            return hash.ToHashCode();
        }

        private int Branches(IReadOnlyList<CondBranch> branches)
        {
            var hash = new HashCode();
            for (var index = 0; index < branches.Count; index++)
            {
                work?.Step();
                hash.Add(Block(branches[index].Body));
                hash.Add(Node(branches[index].Pattern));
            }
            return hash.ToHashCode();
        }

        private int Members(IReadOnlyList<Property> members)
        {
            var hash = new HashCode();
            for (var index = 0; index < members.Count; index++)
            {
                work?.Step();
                hash.Add(Member(members[index]));
            }
            return hash.ToHashCode();
        }

        // SameMember: the name, visibility and exposure; for a captured member the required names and the normalized
        // owner depths; the declared algorithm as a block.
        private static int Member(Property member)
        {
            var hash = new HashCode();
            hash.Add(member.Name);
            hash.Add(member.IsPublic);
            hash.Add(member.Exposure);
            if (member.Exposure == PropertyExposure.LocalOnlyCapturedAncestorParameters)
            {
                for (var index = 0; index < member.RequiredAncestorParameters.Count; index++)
                    hash.Add(member.RequiredAncestorParameters[index]);
                if (OwnerDepths(member) is { } depths)
                {
                    for (var index = 0; index < depths.Count; index++)
                    {
                        hash.Add(depths[index].Name);
                        hash.Add(Math.Max(depths[index].OwnerDepth, -1));
                    }
                }
                else
                {
                    hash.Add(-2);
                }
            }

            hash.Add(Block(member.Value));
            return hash.ToHashCode();
        }

        // SameBlock: a builtin is its builtin; any other block is its declaration identity and the scope it is
        // pre-wired under, by reference. A block with no identity agrees only with itself (the object test of
        // SameMember and of a shared node), so it is its object.
        private static int Block(Algorithm block) => block switch
        {
            Algorithm.Builtin builtin => HashCode.Combine(1, builtin.Id),
            { Declaration: { } declaration } => HashCode.Combine(2, RuntimeHelpers.GetHashCode(declaration),
                block.Parent is { } parent ? RuntimeHelpers.GetHashCode(parent) : 0),
            _ => HashCode.Combine(3, RuntimeHelpers.GetHashCode(block)),
        };

        // The fingerprint of one expression or pattern: its own fields, then its parts' fingerprints in order. A node
        // is opened once: its own fields are read, its parts are kept at the end of `_parts` and queued above it, and it
        // is closed when they are known, which removes them again (the nodes open at one time are one path, so their
        // parts lie in the order they were opened). Reading a node's parts once matters: a dot call without a stored
        // fallback builds its default fallback anew on every read. The graph holds no cycle: the front end elaborates
        // only what the structural preflight admitted.
        private int Node(object root)
        {
            var known = _known ??= new(ReferenceEqualityComparer.Instance);
            if (known.TryGetValue(root, out var ready))
                return ready;

            var pending = _pending ??= new();
            var parts = _parts ??= [];
            // A walk that cancellation stopped leaves its queue behind; what it closed stays known.
            pending.Clear();
            parts.Clear();
            pending.Push((root, 0, Unopened));
            while (pending.TryPop(out var frame))
            {
                work?.Step();
                var (node, own, first) = frame;
                if (first == Unopened)
                {
                    if (known.ContainsKey(node))
                        continue;
                    first = parts.Count;
                    own = Own(node, parts);
                    if (parts.Count > first)
                    {
                        pending.Push((node, own, first));
                        for (var index = first; index < parts.Count; index++)
                        {
                            if (!known.ContainsKey(parts[index]))
                                pending.Push((parts[index], 0, Unopened));
                        }
                        continue;
                    }
                }

                var hash = new HashCode();
                hash.Add(own);
                for (var index = first; index < parts.Count; index++)
                    hash.Add(known[parts[index]]);
                parts.RemoveRange(first, parts.Count - first);
                known.Add(node, hash.ToHashCode());
            }

            return known[root];
        }

        private static int Own(object node, List<object> parts) => node switch
        {
            Expr expression => Own(expression, parts),
            ParameterPattern pattern => Own(pattern, parts),
            Pattern pattern => Own(pattern, parts),
            _ => throw new InvalidOperationException($"No written declaration holds a {node.GetType().Name}."),
        };

        // SameWritten, variant by variant: the tag and the fields it compares, and the parts it queues.
        private static int Own(Expr expression, List<object> parts) => expression switch
        {
            Expr.Num number => HashCode.Combine(1, Unsafe.BitCast<Decimal128, UInt128>(number.Value)),
            Expr.StringLiteral text => HashCode.Combine(2, text.Value),
            Expr.BoolLiteral flag => HashCode.Combine(3, flag.Value),
            Expr.EmptySequence empty => HashCode.Combine(4, empty.Depth),
            Expr.Resolve name => HashCode.Combine(5, name.Name),
            Expr.Param name => HashCode.Combine(6, name.Name),
            Expr.AlgorithmExpr block => HashCode.Combine(7, Block(block.Algorithm)),
            Expr.Capture capture => WithAll(8, parts, capture.Body),
            Expr.ListLiteral list => WithAll(9, parts, list.Items),
            Expr.SequenceSpread spread => With(10, parts, spread.Operand),
            Expr.Unary unary => With(HashCode.Combine(11, unary.Op), parts, unary.Operand),
            Expr.Binary binary => With(HashCode.Combine(12, binary.Op), parts, binary.Left, binary.Right),
            Expr.Comparison comparison => OwnLinks(comparison, parts),
            Expr.Index index => WithAll(With(14, parts, index.Target), parts, index.Selectors),
            Expr.SequenceConstruct join => With(15, parts, join.Left, join.Right),
            Expr.DotCall dot => OwnDotCall(dot, parts),
            Expr.Call call => WithAll(With(17, parts, call.Function), parts, call.Args),
            Expr.Grace grace => With(HashCode.Combine(18, grace.Weight), parts, grace.Inner),
            Expr.NativeCall native => OwnNativeCall(native),
        };

        private static int OwnLinks(Expr.Comparison comparison, List<object> parts)
        {
            var hash = new HashCode();
            hash.Add(13);
            parts.Add(comparison.First);
            for (var index = 0; index < comparison.Links.Count; index++)
            {
                hash.Add(comparison.Links[index].Op);
                parts.Add(comparison.Links[index].Operand);
            }
            return hash.ToHashCode();
        }

        // SameDotCall: the member name, whether an argument bundle is written, the arguments, the target and the
        // effective lexical fallback.
        private static int OwnDotCall(Expr.DotCall dot, List<object> parts)
        {
            var own = HashCode.Combine(16, dot.Name, dot.Args is null);
            if (dot.Args is { } arguments)
                WithAll(own, parts, arguments);
            return With(own, parts, dot.Target, dot.EffectiveLexicalFallback);
        }

        private static int OwnNativeCall(Expr.NativeCall native)
        {
            var hash = new HashCode();
            hash.Add(19);
            hash.Add(native.FnName);
            for (var index = 0; index < native.ArgNames.Count; index++)
                hash.Add(native.ArgNames[index]);
            return hash.ToHashCode();
        }

        // SameParameterPatterns: a capture by its name and kind, a structural pattern by its shape and items.
        private static int Own(ParameterPattern pattern, List<object> parts) => pattern switch
        {
            CaptureParameterPattern capture => HashCode.Combine(20, capture.Name, capture.Kind),
            SequenceValueParameterPattern sequence => WithAll(21, parts, sequence.Items),
            ListValueParameterPattern list => WithAll(22, parts, list.Items),
            UnpackingParameterPattern unpacking => WithAll(23, parts, unpacking.Items),
        };

        // SamePattern: a binder by its name and kind, a literal by its written value, a structural pattern by its items.
        private static int Own(Pattern pattern, List<object> parts) => pattern switch
        {
            Pattern.Bind bind => HashCode.Combine(24, bind.Name, bind.ParameterKind),
            Pattern.LitInt number => HashCode.Combine(25, Unsafe.BitCast<Decimal128, UInt128>(number.Value)),
            Pattern.LitString text => HashCode.Combine(26, text.Value),
            Pattern.LitBool flag => HashCode.Combine(27, flag.Value),
            Pattern.SequenceValue sequence => WithAll(28, parts, sequence.Items),
            Pattern.ListValue list => WithAll(29, parts, list.Items),
        };

        private static int With(int own, List<object> parts, object part)
        {
            parts.Add(part);
            return own;
        }

        private static int With(int own, List<object> parts, object first, object second)
        {
            parts.Add(first);
            parts.Add(second);
            return own;
        }

        private static int WithAll<T>(int own, List<object> parts, IReadOnlyList<T> items) where T : class
        {
            for (var index = 0; index < items.Count; index++)
                parts.Add(items[index]);
            return own;
        }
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
/// option 2, of 2026-12-10, option B-2, and of 2026-12-11 on shared identities). A front-end pass rewrites
/// declarations, and what it publishes can hold one declaration more than once: it elaborates a written body that
/// several binding regions reach (SHARED-GRAPH-1) once per region, and two regions can elaborate it differently
/// (<c>S = F + 0</c>, held by a level whose <c>F</c> takes one argument and by a level whose <c>F</c> takes two, becomes
/// <c>S(x)</c> in one and <c>S(y, z)</c> in the other, and a member that captures at two depths is declared with two
/// owner depths); and the program keeps, as written, whatever the pass does not elaborate, such as the declarations of
/// a host-supplied parent scope, beside its elaboration of the same algorithm. So an identity names one written
/// declaration in what a pass publishes, by ONE RULE applied to every elaboration, the root's included, before the pass
/// publishes, memoizes or embeds it:
/// <list type="bullet">
/// <item>An elaboration that is its SOURCE's written declaration (<see cref="WrittenDeclarations.Same"/>; the source is
/// what the pass elaborated) keeps its source's identity unless it is the unloaded form described below.</item>
/// <item>An elaboration changed by the pass or by loading receives an ELABORATION IDENTITY of the same written
/// declaration (<see cref="DeclarationIdentity.NewElaboration"/>, <see cref="Algorithm.WithElaborationIdentity"/>):
/// the identity of the earlier changed elaboration of that declaration it agrees with, whichever one that is, and a
/// fresh one only when it agrees with none.</item>
/// </list>
/// <b>Two changed elaborations of one declaration therefore hold one identity EXACTLY WHEN they are one written
/// declaration.</b> Being one written declaration is an equivalence, and the pass keeps one elaboration per identity it
/// gave (<see cref="ElaborationClasses"/>), so which elaborations share an identity depends on what they are and never
/// on the order the pass reached them in. The input's algorithms of one identity are one written declaration, so every
/// algorithm the pass publishes under an identity of the input (kept as written, or elaborated unchanged) is that
/// declaration, and every algorithm under an identity the pass gave agrees with the one that first received it: the
/// compiled program holds the one declaration rule (<see cref="WrittenDeclarations"/>) whenever the program the pass
/// received does, whichever occurrences the pass elaborated, and the evaluator judges it with no exemption. A pass
/// produces a declaration after the declarations written in it, so a block written in its rows and an algorithm it
/// declares already carry their own identities when it is compared: a declaration that holds one the pass gave another
/// identity is a changed declaration, and two that hold blocks the pass identified alike agree in them.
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
/// <para><b>Work.</b> An elaboration is compared with its source, as one whole
/// (<see cref="WrittenDeclarations.Difference"/>). One that changed is then compared with the one distinct elaboration
/// its declaration has so far; once a declaration has two or more, with those of them that share its FINGERPRINT
/// (<see cref="WrittenDeclarations.Fingerprints"/>), which is one fingerprint and, collisions aside, at most one
/// comparison. In a provisional view an elaboration that agrees with its source is also asked whether it writes a
/// <c>load</c> directive of its own: its own expressions are read, outside the blocks written there, each node once per
/// pass however many blocks share it. So the work is near-linear in what the pass produces however many distinct
/// elaborations a declaration has, and it observes the operation's cancellation. A pass keeps this table only when its
/// output can hold one declaration twice (<see cref="StaticStructureOperation.MayHoldOneDeclarationTwice"/>,
/// <see cref="WrittenDeclarations.StandaloneElaborations"/>) or when the program holds a deferred branch
/// (<see cref="StaticStructureOperation.HoldsDeferredRegions"/>). Any other program, a parsed one included, holds each
/// declaration once and elaborates it once, so its passes give no identity and compare nothing.</para>
/// <para><b>Deferred branches.</b> Every program, a parsed one included, elaborates the body of a deferred branch MORE
/// THAN ONCE: PROVISIONALLY, by the program's own passes and as if the modules it loads were empty (the placeholder's
/// content, the only form of the body a host can reach), and again from the loaded body, by an operation of its own when
/// a run first selects the branch (B2c), after the program's passes published, and in the order runs select branches,
/// not the order the program declares them. The two can differ: a name only a module declares is an inferred parameter
/// of a block of the view (<c>Q = { A + 1 }</c> becomes <c>Q(A)</c>) and none of the materialized block. Both are
/// identified by this rule (owner decisions of 2026-12-09, option 1, and of 2026-12-11, review-log item 6(c), option
/// (b)): a block an elaboration changed holds an identity of its own, linked to the written declaration and shared with
/// every elaboration it agrees with, and a block it left as written keeps the written identity unless loading changes it.
/// <b>A block that loading changes</b> (owner decision of 2026-12-17, option (b)): a block of a provisional view that
/// writes a <c>load</c> directive of its own, as an <c>open</c> target, in a row or as an alias's target, is the form
/// whose modules are not loaded, and loading changes it as surely as a pass would: the module loader resolves the
/// directive, under the written identity, before the materialization's passes run. So in a provisional view such a block
/// holds an elaboration identity even where the view left it as written (<see cref="Identify"/>), shared with every
/// unloaded form it agrees with, and the loaded form, whose directive is the module, never agrees with it: the two are
/// two elaborations of one written declaration and never share an identity. The blocks around it then differ by this
/// rule. The loaded form keeps what the materialization's passes give it, so a body at a deferred branch and the same
/// body at an eagerly loaded position, both loaded, still share their identities. The materialization's
/// passes read the distinct elaborations the same pass of the program's own elaboration, its provisional views
/// included, and of its earlier materializations gave an identity (<see cref="MaterializedElaborations"/>). So a
/// materialized block shares the identity of the view's block it agrees with, the materializations of one written body
/// in binding regions that elaborate it alike share one identity whichever is selected first, they share it with an
/// eager elaboration of that body that agrees (a body a host holds at a deferred branch and at an eagerly loaded
/// position), and regions that elaborate it differently hold different identities: the identities the program's eager
/// elaboration without the loads gives. A host's change of a declaration that a deferred branch holds is not decided
/// here: the run that selects the branch compares the branch's raw body with the host's other written forms, and a
/// host's copy of a block with the form its identity names (<see cref="WrittenDeclarations.WrittenForms"/>,
/// <see cref="WrittenDeclarations.JoiningBodies"/>).</para>
/// <para><b>Deferred branches only</b> (<paramref name="deferredBranchesOnly"/>): what the passes identify in a program
/// that holds each declaration once apart from its deferred branches, a parsed one. Only the body of a deferred branch
/// has more than one elaboration there, so only what a pass elaborates inside one is compared and identified
/// (<see cref="EnterDeferredBranch"/>); every other algorithm keeps its written identity, and so does the content of a
/// loaded module wherever it is spliced (<see cref="EnterModule"/>), because each pass elaborates a module once for the
/// whole program (Q-32). Whatever a deferred branch inside the module holds is identified again.</para>
/// <para><paramref name="published"/> is what a materialization's table reads and never writes: the distinct
/// elaborations its program's passes and earlier materializations gave an identity. <paramref name="own"/> is where
/// the table records the identities it gives: the program's shared table for the program's own pass, and otherwise a
/// table of its own (<see cref="Own"/>), which a materialization's operation publishes with its units.</para>
/// </summary>
internal sealed class FrontEndElaborations(IReadOnlySet<DeclarationIdentity>? conflicting,
    ElaborationClasses? published = null, ElaborationClasses? own = null, bool deferredBranchesOnly = false,
    CancellationToken cancellationToken = default)
{
    private readonly ElaborationClasses _own = own ?? new();
    private readonly WrittenDeclarations.Fingerprints _fingerprints = new(WrittenDeclarations.CancellableWork(cancellationToken));
    // Whether what the pass is elaborating now is identified: always, unless the table identifies deferred branches only.
    private bool _identifies = !deferredBranchesOnly;
    private DeferredModuleRegion? _provisional;

    /// <summary>The distinct elaborations this table gave an identity of their own, by declaration: what a materialization's operation publishes.</summary>
    internal ElaborationClasses Own => _own;

    /// <summary>
    /// The pass elaborates the body of a DEFERRED BRANCH until the extent ends: what it elaborates there is identified in
    /// every program, because the body is elaborated again. For a provisional view the pass records the forms it
    /// identifies on its own fork of the region. A materialization starts without a provisional view.
    /// </summary>
    internal Extent EnterDeferredBranch(DeferredModuleRegion? provisional = null) => Enter(identifies: true, provisional);

    /// <summary>
    /// The pass elaborates a LOADED MODULE, which it does once for the whole program, until the extent ends: where the
    /// table identifies deferred branches only, the module's content keeps its written identities.
    /// </summary>
    internal Extent EnterModule() => Enter(identifies: !deferredBranchesOnly, provisional: null);

    private Extent Enter(bool identifies, DeferredModuleRegion? provisional)
    {
        var extent = new Extent(this, _identifies, _provisional);
        _identifies = identifies;
        _provisional = provisional;
        return extent;
    }

    /// <summary>One extent of a pass's walk (<see cref="EnterDeferredBranch"/>, <see cref="EnterModule"/>); disposing it restores the extent around it.</summary>
    internal readonly struct Extent(FrontEndElaborations table, bool around, DeferredModuleRegion? provisional) : IDisposable
    {
        public void Dispose()
        {
            table._identifies = around;
            table._provisional = provisional;
        }
    }

    /// <summary>
    /// Gives <paramref name="elaboration"/> the identity of an agreeing elaboration of <paramref name="source"/>,
    /// or a fresh identity if none agrees. A change by loading counts like a change by this pass. In a provisional
    /// view a block that writes its own <c>load</c> directive therefore receives an elaboration identity even if the
    /// pass left it as written. Otherwise unchanged blocks keep their identities, as do conflicting host declarations.
    /// Builtins and deferred placeholders are no occurrences of a declaration. A table that identifies only deferred
    /// branches also leaves everything outside them unchanged.
    /// </summary>
    internal T Identify<T>(Algorithm source, T elaboration) where T : Algorithm
    {
        if (!_identifies || elaboration is Algorithm.Builtin || elaboration.DeferredRegion is not null
            || elaboration.Declaration is not { } declaration || !ReferenceEquals(declaration, source.Declaration))
            return elaboration;
        // The host's own change of a written declaration keeps its identity: admission refuses what of it the passes keep.
        if (conflicting?.Contains(declaration) == true)
            return elaboration;
        if (WrittenDeclarations.Same(source, elaboration, _fingerprints.Work) && !IsUnloadedForm(declaration, elaboration))
            return elaboration;

        // At most one kept elaboration agrees: the two tables hold one per identity, and no two of them agree.
        int? fingerprint = null;
        var earlier = published?.Agreeing(declaration, elaboration, _fingerprints, ref fingerprint)
            ?? _own.Agreeing(declaration, elaboration, _fingerprints, ref fingerprint);
        if (earlier is not null)
        {
            _provisional?.RecordProvisionalBlock(earlier);
            return (T)elaboration.WithElaborationIdentity(earlier.Declaration!);
        }

        var identified = (T)elaboration.WithElaborationIdentity(declaration.NewElaboration());
        _own.Add(declaration, identified);
        _provisional?.RecordProvisionalBlock(identified);
        return identified;
    }

    // Whether `elaboration`, which the pass left as its source wrote it, is the UNLOADED FORM of its written declaration:
    // in a provisional view, a block that still holds its written identity and writes a `load` directive of its own.
    // Loading changes that block, so the view's form and the loaded form are two elaborations of one written declaration.
    private bool IsUnloadedForm(DeclarationIdentity declaration, Algorithm elaboration)
        => _provisional is not null && !declaration.IsElaboration && WritesLoadDirective(elaboration);

    // Whether `block` writes a `load` directive of its own: in one of its own `open` targets, its rows or, for a callable
    // alias, its target, outside the blocks written there, which are declarations of their own (a member's directive is
    // the member's own, and the block that declares it differs from its loaded form in that member's identity).
    private bool WritesLoadDirective(Algorithm block)
    {
        var opens = block.Opens;
        for (var index = 0; index < opens.Count; index++)
        {
            if (HoldsLoadDirective(opens[index]))
                return true;
        }

        // Algorithm.Output includes an alias's target and is empty for a family.
        return HoldsLoadDirective(block.Output);
    }

    // Visit one edge at a time, including a repeated edge to a memoized node. Each frame resumes after its
    // last child. A positive answer belongs to every ancestor still on the stack, so no sibling is needed.
    // The preflight excludes cycles and a nested block is identified separately.
    private bool HoldsLoadDirective(object root)
    {
        var known = _directives ??= new(ReferenceEqualityComparer.Instance);
        var pending = _directivePending ??= new();
        pending.Clear();
        pending.Push((root, 0));
        var found = false;
        while (pending.TryPop(out var frame))
        {
            _fingerprints.Work?.Step();
            var (node, next) = frame;
            if (next == 0)
            {
                if (known.TryGetValue(node, out found))
                    continue;
                found = node is Expr expression && expression.TryGetUnresolvedLoadArguments(out _);
            }

            if (!found && node is not Expr.AlgorithmExpr && AstStructuralPreflight.TryGetChild(node, next, out var child))
            {
                pending.Push((node, next + 1));
                pending.Push((child, 0));
                continue;
            }

            known.Add(node, found);
        }

        return found;
    }

    private Dictionary<object, bool>? _directives;
    private Stack<(object Node, int NextChild)>? _directivePending;
}

/// <summary>
/// <b>THE DISTINCT ELABORATIONS OF EACH DECLARATION</b> that one front-end pass gave an identity of their own
/// (<see cref="FrontEndElaborations"/>): ONE elaboration per elaboration identity, the one that first received it, by
/// the declaration it elaborated and in the order the identities were given. No two kept elaborations of one
/// declaration agree (<see cref="WrittenDeclarations.Same"/>), so a changed elaboration agrees with at most one of
/// them, and <see cref="Agreeing"/> finds that one:
/// <list type="bullet">
/// <item>while a declaration has ONE distinct elaboration, by comparing with it: the common case costs one comparison
/// and no fingerprint;</item>
/// <item>once it has two or more, through an index of them by FINGERPRINT
/// (<see cref="WrittenDeclarations.Fingerprints"/>): the asker's fingerprint, one lookup and a comparison with each
/// kept elaboration of that fingerprint. Agreeing elaborations have one fingerprint, so the one that agrees is among
/// them; those that do not agree share a fingerprint only by collision, so this is one comparison where the linear
/// search it replaces made one per distinct elaboration.</item>
/// </list>
/// The index is derived data: it is brought up to date when a search first needs it, one kept elaboration at a time, so
/// a search that cancellation stops leaves it valid, and adding an elaboration (<see cref="Add"/>,
/// <see cref="AddAll"/>) computes nothing and cannot be cancelled.
/// <para><b>Retained.</b> One reference per elaboration identity and, for a declaration with two or more, one number
/// each: nodes of the pass's output, for as long as the table lives (a pass, or the elaborated tree for the table a
/// program's materializations share, <see cref="MaterializedElaborations"/>).</para>
/// </summary>
internal sealed class ElaborationClasses
{
    // The distinct elaborations of one declaration, in the order they received an identity.
    private sealed class Distinct(Algorithm first)
    {
        internal readonly Algorithm First = first;
        internal List<Algorithm>? Later;
        // Every indexed one by its fingerprint, and how many of First and Later are indexed.
        internal Dictionary<int, List<Algorithm>>? ByFingerprint;
        internal int Indexed;
    }

    private readonly Dictionary<DeclarationIdentity, Distinct> _distinct = [];

    /// <summary>The elaborations kept: one per elaboration identity given.</summary>
    internal int Count { get; private set; }

    /// <summary>
    /// The kept elaboration of <paramref name="declaration"/> that <paramref name="elaboration"/> is one written
    /// declaration with, or null. <paramref name="fingerprint"/> is the asker's memo of the elaboration's own
    /// fingerprint, computed here when a declaration with two or more distinct elaborations first needs it.
    /// </summary>
    internal Algorithm? Agreeing(DeclarationIdentity declaration, Algorithm elaboration,
        WrittenDeclarations.Fingerprints fingerprints, ref int? fingerprint)
    {
        if (!_distinct.TryGetValue(declaration, out var distinct))
            return null;
        if (distinct.Later is not { } later)
            return WrittenDeclarations.Same(distinct.First, elaboration, fingerprints.Work) ? distinct.First : null;

        var byFingerprint = distinct.ByFingerprint ??= [];
        for (; distinct.Indexed <= later.Count; distinct.Indexed++)
        {
            var kept = distinct.Indexed == 0 ? distinct.First : later[distinct.Indexed - 1];
            // Cancellation stops here, before anything is added for this one.
            var key = fingerprints.Of(kept);
            if (!byFingerprint.TryGetValue(key, out var alike))
                byFingerprint.Add(key, alike = []);
            alike.Add(kept);
        }

        if (!byFingerprint.TryGetValue(fingerprint ??= fingerprints.Of(elaboration), out var candidates))
            return null;
        foreach (var candidate in candidates)
        {
            if (WrittenDeclarations.Same(candidate, elaboration, fingerprints.Work))
                return candidate;
        }

        return null;
    }

    /// <summary>Keeps <paramref name="identified"/>, an elaboration of <paramref name="declaration"/> that agrees with none kept, under the fresh identity it received.</summary>
    internal void Add(DeclarationIdentity declaration, Algorithm identified)
    {
        Count++;
        if (_distinct.TryGetValue(declaration, out var distinct))
            (distinct.Later ??= []).Add(identified);
        else
            _distinct.Add(declaration, new(identified));
    }

    /// <summary>Keeps every elaboration of <paramref name="other"/>, none of which agrees with one kept here, in its order.</summary>
    internal void AddAll(ElaborationClasses other)
    {
        foreach (var (declaration, distinct) in other._distinct)
        {
            Add(declaration, distinct.First);
            if (distinct.Later is { } later)
            {
                foreach (var identified in later)
                    Add(declaration, identified);
            }
        }
    }
}

/// <summary>
/// <b>ONE DECLARATION IDENTITY, ONE WRITTEN DECLARATION ACROSS A PROGRAM'S DEFERRED MATERIALIZATIONS</b> (B2c; owner
/// decisions of 2026-12-09, option 1, and 2026-12-10, option B-2). A deferred branch's body is elaborated when evaluation
/// first selects its region (<see cref="DeferredModuleRegion"/>), by a front-end operation of its own, so a written body
/// that several regions reach (one body a host shares between two branches) is elaborated once per region, at different
/// times, and two regions can elaborate it differently (a name that is a parameter in one region and a property in the
/// other). The program therefore keeps, per pass, the distinct elaborations that received an elaboration identity of
/// their own (<see cref="ElaborationClasses"/>): those of the program's own passes
/// (<see cref="StaticStructureOperation.NewElaborations"/> records them as it gives them) and those of every
/// materialization the program published. A materialization's pass identifies its elaborations by the passes' one rule
/// (<see cref="FrontEndElaborations"/>) against these and its own: one that is its source's written declaration keeps
/// that identity, one that changed it receives the identity of the kept elaboration of that declaration it agrees with,
/// and a fresh elaboration identity of the same written declaration when it agrees with none.
/// <para><b>Which elaborations share an identity does not depend on the order runs select branches.</b> Being one
/// written declaration is an equivalence, and a materialization is held against every distinct elaboration kept, so
/// two materializations that agree share an identity whichever was selected first and whatever was selected between
/// them, and a materialization shares the identity of an agreeing eager elaboration. The program's eager passes follow
/// the same rule, so this is the sharing the program's eager elaboration without the loads gives.</para>
/// <para><b>Provisional elaborations.</b> The program's passes elaborate a placeholder's content provisionally, as if
/// the deferred modules were empty, and so does a materialization for a branch its body defers again. A block they
/// change there holds an elaboration identity like any other and is kept here with the rest: a materialized block that
/// agrees with it shares its identity, which is then the identity a host's copy of that placeholder block carries, and
/// one that differs is held against the others and receives an identity of its own, so the host's copy is no second
/// form of it. So does a block there that writes a <c>load</c> directive of its own, which loading changes (owner
/// decision of 2026-12-17, option (b); <see cref="FrontEndElaborations"/>): an unloaded form agrees only with unloaded
/// forms, so a later view of the same body shares its identity and the loaded block never does.</para>
/// <para><b>The host's own change</b> of a declaration the admitted tree holds in two written forms keeps its identity,
/// as in an admission run: <paramref name="conflicting"/> is the admission operation's
/// (<see cref="StaticStructureOperation.ConflictingDeclarations"/>). A change that a deferred branch's body holds is not
/// read then (no raw body of an unselected branch is compared): the run that selects the branch compares the body as
/// the host wrote it (<see cref="WrittenDeclarations.WrittenForms"/>, <see cref="WrittenDeclarations.JoiningBodies"/>).</para>
/// <para><b>Who has one.</b> Every program whose admission met a deferred region
/// (<see cref="StaticStructureOperation.HoldsDeferredRegions"/>): its admission creates this table, its passes record
/// into it, and the program's evaluable elaboration publishes it to the program's module registry
/// (<see cref="ModuleUnitRegistry.MaterializedElaborations"/>). When the passes' output can hold one declaration twice
/// anywhere (<see cref="StaticStructureOperation.MayHoldOneDeclarationTwice"/>, which counts a declaration that two
/// deferred placeholders carry, or a placeholder and another algorithm) the passes identify every elaboration. In any
/// other program, a parsed one included, they identify the bodies of its deferred branches only
/// (<paramref name="deferredBranchesOnly"/>, see <see cref="FrontEndElaborations"/>).</para>
/// <para><b>Retained, and its bound.</b> Per pass (<see cref="ModuleUnitPass"/>), one entry per elaboration identity the
/// program's passes and its published materializations gave: one per distinct elaboration of a declaration, each a
/// node of that pass's output, for the elaborated tree's lifetime. An attempt that publishes nothing publishes no
/// entry. The program's passes write before the table is published; afterwards every access happens inside the
/// loader's materialization gate, the fingerprint index a search brings up to date included.</para>
/// </summary>
internal sealed class MaterializedElaborations(IReadOnlySet<DeclarationIdentity>? conflicting, bool deferredBranchesOnly = false)
{
    private readonly ElaborationClasses[] _identified = [new(), new(), new()];

    /// <summary>The identity table of the program's own <paramref name="pass"/>, which records the identities it gives here.</summary>
    internal FrontEndElaborations BeginProgramPass(ModuleUnitPass pass, CancellationToken cancellationToken)
        => new(conflicting, published: null, own: _identified[(int)pass], deferredBranchesOnly, cancellationToken);

    /// <summary>The identity table of one materialization's <paramref name="pass"/>, reading every distinct elaboration kept so far.</summary>
    internal FrontEndElaborations BeginPass(ModuleUnitPass pass, CancellationToken cancellationToken)
    {
        var table = new FrontEndElaborations(conflicting, published: _identified[(int)pass], own: null, deferredBranchesOnly, cancellationToken);
        // The whole operation elaborates one deferred branch's body.
        table.EnterDeferredBranch();
        return table;
    }

    /// <summary>Publishes the elaborations a published materialization's <paramref name="pass"/> gave a fresh identity.</summary>
    internal void Publish(ModuleUnitPass pass, FrontEndElaborations elaborations)
        => _identified[(int)pass].AddAll(elaborations.Own);

    /// <summary>The entries retained over all passes (test-observable; never a decision input).</summary>
    internal int RetainedEntries => _identified.Sum(pass => pass.Count);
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
