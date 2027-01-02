namespace KatLang;

/// <summary>
/// THE FIXED VERDICT (MOD-10; owner decisions of 2026-12-11, question 2 (c), of 2026-12-12, option (b), of 2026-12-14,
/// option (c), of 2026-12-28, option A, and of 2026-12-29, option 1 and its follow-up): the one question every pass asks on
/// the provisional text of a clause that loads a module, before it withholds a diagnostic of that text — whether the verdict
/// reads only written text no module of the clause can change. One condition decides it for every pass and every diagnostic,
/// whatever its code: no list of kinds is kept, and a new error code joins without a decision. A fixed verdict is reported before
/// the clause is selected, as the very diagnostic the pass gives the same text when the clause is selected (the same code,
/// message, fields and position), and in the order the passes give it for the same clause without its load. Every other
/// verdict waits for the clause's selection (<see cref="DeferredModuleRegion"/>), only for a reason MOD-10 names. Nothing is
/// acquired, fetched or elaborated for the question: it reads the provisional text the pass is walking anyway, elaborated as
/// if the clause's modules were empty, and the facts of the written text recorded when detection first reached it
/// (<see cref="Clause"/>).
/// <para>ONE EXCEPTION TO THE SAME PLACE. A closed body reports a name once, and a module can decide which of its uses comes
/// first although the name is undeclared under every module. The report then stands at the first use that is certain now, with
/// that use's wording and order. The loaded text could give an earlier one.</para>
/// <para>WHY THE ANSWER CANNOT CHANGE. A module enters a clause only through a <c>load</c> directive, as an <c>open</c>
/// target or as a load value. An <c>open</c> supplies a name only where no level declares it (RES-02), inference makes a
/// parameter only of a name nothing binds (PAR-03), automatic forwarding passes on the bindings written names already have,
/// never an opened name (Q-04), and no source, a module included, can declare <c>load</c> (Q-62). So a verdict is fixed when
/// everything it reads is one of these:</para>
/// <list type="bullet">
/// <item>a name the owner walk finds, which consults no <c>open</c> (a prelude name included: an opened member never shadows
/// it), or the reserved <c>load</c>, which nothing declares;</item>
/// <item>which providers of one level decide a name, several being an ambiguity, when no level up to and including the
/// deciding one holds an <c>open</c> that may be a module's (<see cref="ConsultsModule"/>): an <c>open</c> supplies names to
/// its own body and the bodies inside it only. No list inferred farther out than that level may be able to gain the name either
/// (<see cref="FartherListMayGain"/>): the owner walk finds a parameter before it reads any <c>open</c> (RES-02), those
/// providers' included;</item>
/// <item>that some <c>open</c> supplies a name, whichever one, which is the whole reason a Grace marker on it is refused
/// (PAR-06), when one of its supplies lasts whatever the modules hold (<see cref="SupplyLasts"/>) and no list inferred farther
/// out can gain the name. A module can put another provider before or beside that one, so this says nothing about which
/// provider decides the name, or how many;</item>
/// <item>a free name when no level its lookup consults holds such an <c>open</c> and no list inferred around it can gain the
/// name (<see cref="FixesAbsentName"/>): a module in any block of the clause can make a dot edge of an enclosing level fall
/// back to a name it does not use now (DOT-05), and the level then infers that name (PAR-03);</item>
/// <item>a declaration written outside the clause, which the program elaborated before any module of the clause is known
/// (a module the program itself has loaded counts only for a never-passing path and for the route of an edge), or what the
/// clause's written text alone gives one of the clause's declarations — a binder, a written parameter list, the members a
/// body declares and their visibility (<see cref="Fixes(BindingSource)"/>);</item>
/// <item>a parameter list a body of the clause infers when no module can reach it (<see cref="FixesList"/>): no level from
/// the body up to the clause holds an <c>open</c> that may be a module's, and no inferring one of them reads, at any depth,
/// a load directive or a name whose declaration may read a module (<see cref="Clause"/>); the signature of a declaration of
/// the clause under the same condition (<see cref="FixesWritten"/>);</item>
/// <item>the structure of a receiver or <c>open</c> target reached by such a name and such steps (<see cref="FixedPath"/>);</item>
/// <item>the route of a dot edge whose receiver no module can change, a certain miss included (<see cref="MayChange"/>).</item>
/// </list>
/// A verdict that reads anything else waits: a name only an <c>open</c> could supply, a load value of the clause, a list a
/// module can reach, a structure behind a reference whose target the written text does not show. The test is made on names:
/// a verdict can wait although no module could in fact change it, never be given too early. The never-passing judgment
/// asks the same question of the classified text, where it can also prove a declaration of the clause fixed
/// (<see cref="NeverPassingReadValidator"/>, <c>ClauseText</c>).
/// <para>One instance serves one pass's walk of one clause, the outermost loading clause it meets: a clause nested in the
/// text is part of it, loading or not, and becomes a region of its own only when the body around it materializes.</para>
/// </summary>
internal sealed class FixedVerdicts
{
    /// <summary>
    /// Facts of the clause's original text, before directive bodies can be replaced by modules, recorded once when detection
    /// first reaches it: the names whose declarations may read a module (MODULE NAMES: a declaration whose text, at any depth, holds a load directive or reads such a name — closed under reading,
    /// and made on names, so two declarations of one name answer together), and for each written body whether its text
    /// may reach a module (it holds a load directive or reads a module name) and whether its own <c>open</c> list may open
    /// one (a target that holds a directive or reads a module name).
    /// </summary>
    internal sealed class Clause
    {
        private readonly HashSet<string> _moduleNames;
        private readonly Dictionary<DeclarationIdentity, Body> _bodies;

        private Clause(HashSet<string> moduleNames, Dictionary<DeclarationIdentity, Body> bodies)
        {
            _moduleNames = moduleNames;
            _bodies = bodies;
        }

        /// <summary>What the written text of one body gives: whether it may reach a module, and whether its opens may open one.</summary>
        internal readonly record struct Body(bool Reaches, bool OpensModule);

        /// <summary>The facts of the written body <paramref name="body"/> is (an elaboration answers for its written declaration).</summary>
        internal bool TryGetBody(Algorithm? body, out Body facts)
        {
            facts = default;
            return body?.Declaration?.Written is { } written && _bodies.TryGetValue(written, out facts);
        }

        /// <summary>Whether <paramref name="expr"/> holds a load directive or reads a module name, at any depth.</summary>
        internal bool ReadsModule(Expr expr, CancellationToken cancellationToken)
        {
            var pending = new Stack<object>();
            var seen = new HashSet<object>(ReferenceEqualityComparer.Instance);
            pending.Push(expr);
            while (pending.TryPop(out var node))
            {
                cancellationToken.ThrowIfCancellationRequested();
                if (node is Expr read && Reaches(read)) return true;
                foreach (var child in Children(node))
                {
                    if (seen.Add(child)) pending.Push(child);
                }
            }

            return false;
        }

        private bool Reaches(Expr expr)
            => expr.TryGetUnresolvedLoadArguments(out _) || NameOf(expr) is { } name && _moduleNames.Contains(name);

        // The name an occurrence reads: a bare name, a parameter read, or a member step (a step may fall back to the name).
        private static string? NameOf(Expr expr) => expr switch
        {
            Expr.Resolve(var name) => name,
            Expr.Param(var name) => name,
            Expr.DotCall dotCall => dotCall.Name,
            _ => null,
        };

        // The nodes below one node of the text. An algorithm's own children are read by kind, so a runtime scope context a
        // host placed on it is not text.
        private static IEnumerable<object> Children(object node)
        {
            if (node is Algorithm algorithm)
            {
                foreach (var target in algorithm.Opens) yield return target;
                foreach (var property in algorithm.Properties) yield return property.Value;
                foreach (var row in algorithm.Output) yield return row;
                foreach (var branch in algorithm.Branches)
                {
                    yield return branch.Pattern;
                    yield return branch.Body;
                }

                foreach (var parameter in algorithm.ParameterPatterns) yield return parameter;
                yield break;
            }

            for (var index = 0; AstStructuralPreflight.TryGetChild(node, index, out var child); index++)
                yield return child;
        }

        /// <summary>
        /// Every load is a direct property of the branch body and no occurrence in the clause reads any of
        /// those properties. A module is rooted at the prelude and its holder is its only way into this text.
        /// Even a chain of references (OD-D) cannot reach one in this case.
        /// </summary>
        internal bool UnusedHoldersOnly { get; private init; }

        /// <summary>
        /// Mark the written nodes that reach a directive. Propagate to parents and, at a property, to readers
        /// of its name. A shared expression may have many paths but contributes its children only once.
        /// </summary>
        internal static Clause Of(Algorithm body, CancellationToken cancellationToken)
        {
            var indices = new Dictionary<object, int>(ReferenceEqualityComparer.Instance);
            var nodes = new List<(object Node, int Parent, bool OpenTarget, string? Property)>();
            var otherParents = new Dictionary<int, List<(int Parent, bool OpenTarget)>>();
            var readers = new Dictionary<string, List<int>>(StringComparer.Ordinal);
            var directives = new List<int>();
            var unusedHoldersOnly = true;
            Add(body, -1);
            for (var i = 0; i < nodes.Count; i++)
            {
                cancellationToken.ThrowIfCancellationRequested();
                var (node, parent, _, _) = nodes[i];
                if (node is Algorithm algorithm)
                {
                    foreach (var target in algorithm.Opens) Add(target, i, openTarget: true);
                    foreach (var property in algorithm.Properties) Add(property.Value, i, name: property.Name);
                    foreach (var row in algorithm.Output) Add(row, i);
                    foreach (var branch in algorithm.Branches) Add(branch.Body, i);
                    continue;
                }

                if (node is Expr expr)
                {
                    if (expr.TryGetUnresolvedLoadArguments(out _))
                    {
                        directives.Add(i);
                        if (nodes[parent] is not (Algorithm holder, 0, _, not null) || !IsLoadValue(holder))
                            unusedHoldersOnly = false;
                    }

                    if (NameOf(expr) is { } name)
                    {
                        if (!readers.TryGetValue(name, out var uses)) readers.Add(name, uses = []);
                        uses.Add(i);
                    }
                }

                foreach (var child in Children(node)) Add(child, i);
            }

            var moduleNames = new HashSet<string>(StringComparer.Ordinal);
            var reaches = new bool[nodes.Count];
            var opensModule = new bool[nodes.Count];
            var queue = new Queue<int>();
            foreach (var directive in directives) Mark(directive);
            while (queue.TryDequeue(out var index))
            {
                cancellationToken.ThrowIfCancellationRequested();
                var (_, parent, openTarget, name) = nodes[index];
                if (name is not null && moduleNames.Add(name) && readers.TryGetValue(name, out var uses))
                {
                    unusedHoldersOnly = false;
                    foreach (var reader in uses) Mark(reader);
                }

                if (parent >= 0) Mark(parent, openTarget);
                if (otherParents.TryGetValue(index, out var others))
                {
                    // A shared load might also occur outside its holder.
                    unusedHoldersOnly = false;
                    foreach (var other in others) Mark(other.Parent, other.OpenTarget);
                }
            }

            var bodies = new Dictionary<DeclarationIdentity, Body>(ReferenceEqualityComparer.Instance);
            for (var i = 0; i < nodes.Count; i++)
            {
                if (nodes[i].Node is not Algorithm algorithm || algorithm.Declaration?.Written is not { } written) continue;
                bodies.TryGetValue(written, out var known);
                bodies[written] = new Body(known.Reaches || reaches[i], known.OpensModule || opensModule[i]);
            }

            return new Clause(moduleNames, bodies) { UnusedHoldersOnly = unusedHoldersOnly && directives.Count > 0 };

            void Add(object node, int parent, bool openTarget = false, string? name = null)
            {
                if (indices.TryAdd(node, nodes.Count))
                {
                    nodes.Add((node, parent, openTarget, name));
                    return;
                }

                // Inspect has already excluded algorithms with multiple parents. A shared expression
                // still has to mark every parent, including both an open target and an output row.
                var index = indices[node];
                if (!otherParents.TryGetValue(index, out var others)) otherParents.Add(index, others = []);
                others.Add((parent, openTarget));
            }

            void Mark(int index, bool openTarget = false)
            {
                if (openTarget) opensModule[index] = true;
                if (reaches[index]) return;
                reaches[index] = true;
                queue.Enqueue(index);
            }
        }
    }

    // Check once at detection. Host-built content that places one body at several places of the clause gives what the body
    // declares no one site, so it has no facts (the census includes algorithms below a shared expression in a host tree).
    internal static Clause? Inspect(Algorithm body, CancellationToken cancellationToken)
        => SharedBodyCensus.Of(body, cancellationToken) is null ? Clause.Of(body, cancellationToken) : null;

    private readonly Clause _clause;
    private readonly CancellationToken _cancellationToken;

    // The level of the family the clause belongs to, and every level around it: what is declared there is the program's. A
    // level is known by its key in the admitting operation when it has one (Identity), so a level the owner walk returns from
    // the operation's lookup facts is the same level as the one the pass built.
    private readonly HashSet<object> _around = [];

    // The answer of FixesList for each level asked (a level answers for its whole chain), and whether one of a level's own
    // opens may be a module's (OpensModule). Neither reads the name a question is about. One entry per level of the clause.
    private readonly Dictionary<ElaboratedPropertyScope, bool> _fixedLists = new(ReferenceEqualityComparer.Instance);
    private readonly Dictionary<ElaboratedPropertyScope, bool> _moduleOpens = new(ReferenceEqualityComparer.Instance);

    // Each question concerns a name's dot edges in one list, the reference row of one body (Name is null), or whether the
    // opens from one level outward keep supplying a name (Supplied). Its answer is null while the proof is under way, true
    // once the proof is complete, and false once the proof is given up, which is final.
    private readonly record struct Dependency(StaticScopeKey Scope, string? Name, bool Parameter = false, bool Supplied = false);
    private readonly Dictionary<Dependency, bool?> _fixedRoutes = [];

    // The same questions asked for a name an open supplies nearer the site (FartherListMayGain, SupplyLasts). They read an open
    // farther out more exactly, so the two walks keep their answers apart.
    private readonly Dictionary<Dependency, bool?> _fixedRoutesBehindOpens = [];

    // Only a level where several written targets can name the same provider needs their individual paths.
    private Dictionary<StaticScopeKey, ILookup<StaticScopeKey?, Expr>>? _providerPaths;

    /// <summary>
    /// How the written paths of ONE provider of ONE open level reach it, found once for every name it supplies there: a path
    /// says where a target leads, never which member is read. <c>Lasts</c> when one of them is fixed by itself. Otherwise
    /// <c>Paths</c> holds what each path that can still be proved depends on, in written order and never merged: two paths to one
    /// provider can differ once a module is loaded. A path that reads a refused answer is dropped from the end for good.
    /// </summary>
    private sealed record SupplyPaths(bool Lasts, List<Dependency[]> Paths);

    // Keyed by the level's own provider object, which belongs to that level's retained list alone. Only the walk behind an open
    // asks for them (KeepsSupplying), so a path dropped for good was refused by the answers of that walk.
    private readonly Dictionary<ResolvedOpenProvider, SupplyPaths> _supplyPaths = new(ReferenceEqualityComparer.Instance);

    // The evidence of the question being asked: what it still has to prove, and the providers whose other paths are left to
    // try. Both are empty between questions. They share one ledger with the answers above (Keep).
    private readonly Stack<(Dependency Check, bool Finish)> _pending = new();
    private readonly Stack<(int Depth, List<Dependency[]> Paths, int Left)> _alternatives = new();
    private int _pendingSlots;
    private int _alternativeSlots;
    private StaticQueryResourceBudget? _resources;
    private FrontEndTraversalObservations? _observations;
    private long _kept;

    /// <param name="diagnostics">The pass's own bag, which a fixed verdict is reported into at the place the walk gives it.</param>
    /// <param name="family">The level the clause's family is declared at: its branch bodies are the levels below it.</param>
    /// <param name="clause">The facts recorded when detection first reached this text.</param>
    /// <param name="cancellationToken">The pass's token, observed by the walks of an expression's names.</param>
    internal FixedVerdicts(DiagnosticBag diagnostics, ElaboratedPropertyScope? family, Clause clause,
        CancellationToken cancellationToken = default)
    {
        _clause = clause;
        _cancellationToken = cancellationToken;
        Diagnostics = diagnostics;
        for (var level = family; level is not null; level = level.Parent) _around.Add(Identity(level));
    }

    /// <summary>The bag a fixed verdict is reported into.</summary>
    internal DiagnosticBag Diagnostics { get; }

    /// <summary>
    /// Gives back what this walk of the clause kept: every answer, path and stack place, one slot each on the ledger of the
    /// operation that asked (<see cref="MayChange"/>). The pass calls it where the walk ends, however it ends.
    /// </summary>
    internal void Release()
    {
        _resources?.Release(_kept);
        _observations?.RecordFixedVerdictEvidence(_kept);
        _kept = 0;
    }

    private void Keep(long slots)
    {
        _resources!.Reserve(slots, _cancellationToken);
        _kept += slots;
    }

    /// <summary>What a name lookup of a verdict reads.</summary>
    internal enum NameRead
    {
        /// <summary>The reserved <c>load</c>: no source declares it, so no <c>open</c> can supply it (Q-62).</summary>
        Reserved,

        /// <summary>A binding on a parameter list or in a branch pattern.</summary>
        Binding,

        /// <summary>A declaration the owner walk finds without an open, read for its value: its structure and signature.</summary>
        Declaration,

        /// <summary>
        /// A name no level declares or binds and no <c>open</c> supplies: the opens of every level are read, and every list
        /// inferred around the site. A bare name and the name a certain miss falls back to are read alike.
        /// </summary>
        Unbound,

        /// <summary>
        /// Which providers of one level decide a name: the opens of every level up to that one are read, and every list
        /// inferred farther out, whose parameter the owner walk would find first.
        /// </summary>
        Opened,

        /// <summary>
        /// Only that some <c>open</c> supplies a name, not which one: one supply must last (<see cref="SupplyLasts"/>), and the
        /// same lists are read. No provider, unique lookup, callable or exposure follows from this answer.
        /// </summary>
        Supplied,
    }

    // Whether the owner walk found a written declaration at the head of an open target (openTarget) or bare callee, or the
    // head is an inline block, and the steps lead where the written text fixes. The reporting pass already selected the
    // remaining steps using the declaring scope's own facts. A verdict that reads the declaration's signature
    // (readsSignature) reads the parameter lists of a declaration of the clause too.
    internal bool FixesDeclaration(ElaboratedPropertyScope site, Expr path, bool readsBindings = false, bool readsSignature = true,
        bool openTarget = false)
        // The resolver has already identified the callee and its signature. When every load is
        // isolated in an unread property, no name along that resolution can depend on a module.
        => !openTarget && _clause.UnusedHoldersOnly || path.UnwrapGraceOperand().OpenTargetHead() switch
        {
            Expr.Resolve(var name) => Fixes(site, name, NameRead.Declaration, path: path, readsBindings: readsBindings,
                readsSignature: readsSignature),
            // An inline block an open target writes is a region at the prelude, whose members read its own text alone; a
            // block a callee path writes stands at the site.
            Expr.AlgorithmExpr => FixedPathTo(path, site, openTarget, out var end, out var endLevel)
                && (!readsSignature || end is null || FixesSignature(end, endLevel!))
                && (!readsBindings || FixesBindings(site)),
            _ => false,
        };

    /// <summary>
    /// Whether the verdict that <c>open</c> target <paramref name="target"/>, written at <paramref name="site"/>, resolves to
    /// nothing is fixed: its head is declared on the owner walk or is an inline block, and each step's receiver is a
    /// written provider (a missing, private or branch-only step is then missing whatever the modules hold, since a module
    /// declares no member of the clause's text); or its head no level declares (a head resolves through no <c>open</c>,
    /// MOD-03) and no list that could gain it as a parameter is one a module can reach (<see cref="FixesAbsentName"/>).
    /// </summary>
    internal bool FixesUnresolvedTarget(ElaboratedPropertyScope site, Expr target)
    {
        if (!FixedPath(target, site, openTarget: true)) return false;
        return target.OpenTargetHead() is not Expr.Resolve(var name)
            || ElaboratedScopeLookup.SelectOwnedDeclaration(site, name, ElaboratedScopeLookup.OwnParameterBindings.Instance)
                .Kind != OwnedDeclarationKind.None
            || FixesAbsentName(site);
    }

    /// <summary>
    /// Whether a name no level from <paramref name="site"/> up declares or binds stays so whatever the modules hold, once no
    /// <c>open</c> of a module can supply it: a module declares nothing in the clause's text, so the name can only become a
    /// parameter, of a level that infers its list. A list no module can change (<see cref="FixesList"/>) gains none, and
    /// neither does any list around it. Every other list is asked about <paramref name="free"/>, a name the opens leave free
    /// too (<see cref="MayGain"/>). The head of an <c>open</c> target (null) resolves through no <c>open</c> (MOD-03), so the
    /// rows around it may read its name as an opened one: it waits for every list a module can reach.
    /// </summary>
    private bool FixesAbsentName(ElaboratedPropertyScope site, string? free = null)
    {
        for (var level = site; InClause(level); level = level.Parent!)
        {
            if (ParametersOf(level) != BindingSource.Inferred) continue;
            if (FixesList(level)) return true;
            if (free is null || MayGain(level, free)) return false;
        }

        return true;
    }

    /// <summary>
    /// Whether a module can make the list <paramref name="level"/> infers gain <paramref name="name"/>. A direct read
    /// would bind it already unless an open supplies it. A dot edge can start falling back to it (DOT-05).
    /// </summary>
    /// <param name="level">The level whose list is asked about.</param>
    /// <param name="name">The name the list does not hold now.</param>
    /// <param name="behindOpen">Whether an <c>open</c> nearer the site decides the name (<see cref="FartherListMayGain"/>).
    /// A level farther out can then hold a module's <c>open</c>, and an <c>open</c> can bind the name there too.</param>
    private bool MayGain(ElaboratedPropertyScope level, string name, bool behindOpen = false)
        => MayChange(level, name, receiver: null, behindOpen);

    /// <summary>
    /// Whether a dot edge of a closed body at <paramref name="site"/>, which certainly lacks its member on
    /// <paramref name="receiver"/> in the provisional text, lacks it whatever the modules hold, so that the edge needs its
    /// lexical fallback. No module can then change where the receiver leads, by its dependencies (<see cref="MayChange"/>) or
    /// by its written path alone (<see cref="FixedPath"/>), or the receiver is a computed value, which declares no member. A
    /// load directive is neither: its module replaces it.
    /// </summary>
    internal bool FixesMiss(ElaboratedPropertyScope site, Expr receiver)
        => receiver.UnwrapGraceOperand().OpenTargetHead().UnwrapGraceOperand() switch
        {
            // A path under a host's Grace is followed as a path.
            Expr.Resolve or Expr.AlgorithmExpr or Expr.Param or Expr.DotCall { Args: null }
                => !MayChange(site, name: null, receiver) || FixedPath(receiver, site, openTarget: false),
            var computed => !computed.TryGetUnresolvedLoadArguments(out _),
        };

    /// <summary>
    /// Whether a module can make the list <paramref name="level"/> infers gain <paramref name="name"/>, or end every supply of
    /// the name from the selected providers outward (<paramref name="initialSupply"/>), or else change where the receiver
    /// <paramref name="receiver"/> of a dot edge at the level leads, and with it the edge's route.
    /// The route can depend on another inferred name or on a reference's formation. Prove these dependencies first, once
    /// per scope, without recursion. A question in progress answers false: a cycle is no evidence of a fixed route, unless
    /// it is a chain of references that leads back to itself.
    /// <para>THE EVIDENCE HAS ONE LEDGER, the one of the operation that asks. Each step is a unit of work: a check taken up or
    /// finished, a provider, a path to it, a link looked back at. Each answer, each path and each place of the two stacks at
    /// their largest is a slot until the clause's walk ends (<see cref="Release"/>). So all the evidence of a clause together
    /// stays within the operation's own limits, and a limit it exceeds stops the operation: no verdict, neither a fixed nor a
    /// waiting one, follows from evidence that was not finished.</para>
    /// </summary>
    private bool MayChange(ElaboratedPropertyScope level, string? name, Expr? receiver, bool behindOpen = false,
        OpenNameSelection initialSupply = default)
    {
        if (_clause.UnusedHoldersOnly) return false; // no name of the unit leads to a module
        if (level.StaticContext is not { } context) return true;
        var routes = behindOpen ? _fixedRoutesBehindOpens : _fixedRoutes;
        var operation = context.Operation;
        (_resources, _observations) = (operation.Queries.Resources, operation.Queries.Observations);
        var pending = _pending;
        // A supply through a reference is another way to keep a name out of the list. Its dependencies belong to
        // the name's finish frame. Try them only if the other evidence fails, still on this one iterative walk.
        var alternatives = _alternatives;
        if (receiver is not null)
        {
            if (!FixesRoute(level, receiver, chase: false))
            {
                Abandon(0);
                return true;
            }
        }
        else
        {
            var first = new Dependency(context.Key, name, Supplied: initialSupply.Level is not null);
            if (routes.TryGetValue(first, out var known)) return known is not true;
            Ask(first);
        }

        while (pending.TryPop(out var item))
        {
            Step();
            var (check, finish) = item;
            if (finish)
            {
                while (alternatives.TryPeek(out var unused) && unused.Depth > pending.Count) alternatives.Pop();
                routes[check] = true;
                continue;
            }

            if (routes.TryGetValue(check, out var answer) ? answer ?? LeadsBack(check) : Schedule(check)) continue;
            if (!Resume()) return true;
        }

        return false;

        void Step() => _resources.Work(1, _cancellationToken);

        void Ask(Dependency check, bool finish = false)
        {
            if (pending.Count == _pendingSlots)
            {
                Keep(1);
                _pendingSlots++;
            }
            pending.Push((check, finish));
        }

        // Drops what is above the depth. A check whose proof ends there unfinished is refused. Unvisited siblings have no answer.
        void Abandon(int depth)
        {
            while (pending.Count > depth)
            {
                if (pending.Pop() is (var dropped, Finish: true)) routes[dropped] = false;
            }
        }

        // Resume at the nearest name with another possible proof, retaining its finish frame so only a completed proof can
        // mark the name fixed. Take the provider's last path not tried for this name. One that reads a refused answer before
        // any open one proves nothing for any name, now or later.
        bool Resume()
        {
            while (alternatives.TryPop(out var next))
            {
                Abandon(next.Depth);
                var paths = next.Paths;
                for (var left = Math.Min(next.Left, paths.Count); left > 0;)
                {
                    Step();
                    var checks = paths[--left];
                    if (IsRefused(checks))
                    {
                        if (left == paths.Count - 1) paths.RemoveAt(left);
                        continue;
                    }

                    if (left > 0) alternatives.Push((next.Depth, paths, left));
                    foreach (var dependency in checks) Ask(dependency);
                    return true;
                }
            }

            Abandon(0);
            return false;
        }

        // In the order the checks are taken up, the last first. One without an answer, or still under way, has to be asked.
        bool IsRefused(Dependency[] checks)
        {
            for (var i = checks.Length - 1; i >= 0; i--)
            {
                if (!routes.TryGetValue(checks[i], out var answer) || answer is null) return false;
                if (answer is false) return true;
            }

            return false;
        }

        // Whether a chain of references returns to a body it is still following. All else its links depend on is proved
        // by now. So its links read nothing a module supplies, and no module can change which of them are references (OD-D).
        bool LeadsBack(Dependency check)
        {
            foreach (var (link, finish) in pending)
            {
                Step();
                if (!finish || link.Name is not null) return false;
                if (link == check) return true;
            }

            return false;
        }

        bool Schedule(Dependency check)
        {
            // Most lists around a name never write it. Nothing makes such a list gain it, so there is no answer to keep.
            if (check is { Name: { } written, Parameter: false, Supplied: false } && !operation.Queries.WritesUse(check.Scope, written))
                return true;
            Keep(1);
            routes.Add(check, null);
            Ask(check, finish: true);
            // Only the initial question can ask about supply itself. Keep the detector's selection, including its
            // actual level, instead of selecting the same providers again from a reconstructed level.
            if (check.Supplied) return check.Name is not null && KeepsSupplying(initialSupply, check.Name);
            var site = operation.LookupLevel(check.Scope);
            if (check.Name is null)
                return operation.Queries.ReferenceRowOf(check.Scope) is not { } row || FixesRoute(site, row, chase: true);

            var uses = operation.Queries.WrittenUses(check.Scope, check.Name);
            // Only a name nothing binds joins a list (PAR-03). Even if the first open stops supplying it, a farther
            // one may still prevent promotion. In the absence of every supply the uses must all stay member reads.
            if (behindOpen && !check.Parameter && (uses.Direct || uses.Fallbacks.Count > 0)
                && ElaboratedScopeLookup.SelectFirstOpenLevel(site, check.Name) is { Count: > 0 } supply)
            {
                if (KeepsSupplying(supply, check.Name)) return true;
                return !uses.Direct && uses.Fallbacks.All(edge =>
                    operation.Miss(check.Scope, edge) == LexicalFallbackSelection.Never
                    && (FixedPath(edge.Target, site, openTarget: false) || FixesRoute(site, edge.Target, chase: false)));
            }

            if (uses.Direct) return check.Parameter;
            if (uses.Fallbacks.Count == 0) return !check.Parameter;

            // At a farther level a different open may decide the name. A parameter supplied only by a fallback must
            // keep that fallback, just as an absent name must stay absent. Behind an open the supply is settled above, and
            // a module can only bind the name at this level, which keeps it out of the list.
            if (!behindOpen && ConsultsModule(site, upTo: null)) return false;
            // One certain, fixed miss suffices to keep the parameter even if a different edge can change its route.
            if (check.Parameter && uses.Fallbacks.Any(edge =>
                operation.Miss(check.Scope, edge) == LexicalFallbackSelection.Always && FixedPath(edge.Target, site, openTarget: false)))
                return true;
            foreach (var edge in uses.Fallbacks)
                if (!FixesRoute(site, edge.Target, chase: false)) return false;
            return true;
        }

        // Follow the dependencies of the path, leaving member and reference selection to Q3. The final declaration
        // of a reference row continues OD-D's cycle check even if it is a carrier with a namespace of its own.
        bool FixesRoute(ElaboratedPropertyScope site, Expr path, bool chase)
        {
            var scope = site.StaticContext!.Key;
            var inRow = chase;
            path = path.UnwrapGraceOperand();
            while (path is Expr.DotCall { Args: null } step)
            {
                _cancellationToken.ThrowIfCancellationRequested();
                var receiver = operation.Receiver(scope, step.Target);
                if (receiver.Kind == StaticStructuralMemberProviderKind.LexicalReference) return false;
                if (receiver is { Algorithm: { } body, Scope.BodyKey: { } key }
                    && ElaboratedScopeLookup.TryLookupProperty(body, step.Name) is { } member)
                {
                    if (!FixedBody(member.Property.Value, key, chase)) return false;
                }
                // OD-D's lower reading of a row still follows a reference whose chain leads back (StaticCycleCheck.None).
                // A member only that reading finds leads where nothing here has asked.
                else if (inRow && operation.Receiver(scope, step.Target, StaticCycleCheck.None).Algorithm is { } lower
                    && ElaboratedScopeLookup.TryLookupProperty(lower, step.Name) is not null) return false;
                path = step.Target.UnwrapGraceOperand();
                chase = false;
            }

            if (path is Expr.AlgorithmExpr(var block)) return FixedBody(block, scope, chase);
            if (path is not Expr.Resolve(var head)) return path is Expr.Num or Expr.StringLiteral or Expr.BoolLiteral;
            var owned = ElaboratedScopeLookup.SelectOwnedDeclaration(site, head, ElaboratedScopeLookup.OwnParameterBindings.Instance);
            if (owned.TryGetParameter(out var binding))
            {
                if (Fixes(ParametersOf(binding)) || FixesList(binding)) return true;
                if (binding.StaticContext is not { } owner || ConsultsModule(binding, upTo: null)) return false;
                Ask(new(owner.Key, head, Parameter: true));
                // A lone path through an enclosing parameter infers no member names (OD-B). A head owned here
                // could become such a capture if an outer list gains it.
                return !ReferenceEquals(owner.Key, scope) || FixedFartherLists(binding, head);
            }
            if (owned.TryGetProperty(out var declaring, out var hit))
                return declaring.StaticContext is { } declaration && FixedBody(hit.Property.Value, declaration.Key, chase);

            var opened = ElaboratedScopeLookup.SelectFirstOpenLevel(site, head);
            if (opened.Level is not { } opening || ConsultsModule(site, opening) || !FixedFartherLists(opening, head)) return false;
            // Two written providers still refuse the read. A single provider's member is read in its declaring scope.
            return opened.Single is not { } single || single.Provider.Level.StaticContext is { } provider
                && FixedBody(single.Hit.Property.Value, operation.ContextOf(provider.Key, single.Provider.Target), chase);
        }

        bool FixedBody(Algorithm body, StaticScopeKey declaring, bool chase)
        {
            if (!_clause.TryGetBody(body, out _)) return true; // outside the pending unit
            if (IsLoadValue(body)) return false;
            if (ReferenceEquals(ElaboratedScopeLookup.StaticReceiverStructure(body), body))
            {
                if (MayBecomeReference(body, operation.LookupLevel(declaring))) return false;
                if (!chase) return true;
            }

            Ask(new(operation.ContextOf(declaring, body), null));
            return true;
        }

        // An inferred parameter farther out precedes every open on the owner walk (RES-02).
        bool FixedFartherLists(ElaboratedPropertyScope from, string head)
        {
            for (var outer = from.Parent; outer is not null && InClause(outer) && !FixesList(outer); outer = outer.Parent)
            {
                if (ParametersOf(outer) != BindingSource.Inferred) continue;
                if (outer.StaticContext is not { } ancestor) return false;
                Ask(new(ancestor.Key, head));
            }
            return true;
        }

        // Any stable supply suffices, even one hidden behind a changeable open. Return immediately for a written
        // path or a provider outside the unit. Keep each reference's dependencies separately: failure to prove
        // one reference stable says nothing about another or about the receivers in the list's own rows.
        bool KeepsSupplying(OpenNameSelection supply, string supplied)
        {
            while (supply.Level is { } opening)
            {
                if (!InClause(opening)) return true;
                for (var i = 0; i < supply.Count; i++)
                {
                    Step();
                    var (lasts, paths) = PathsTo(supply[i].Provider, opening);
                    if (lasts) return true;
                    if (paths.Count == 0) continue;
                    if (alternatives.Count == _alternativeSlots)
                    {
                        Keep(1);
                        _alternativeSlots++;
                    }
                    alternatives.Push((pending.Count, paths, paths.Count));
                }

                if (opening.Parent is null) break;
                supply = ElaboratedScopeLookup.SelectFirstOpenLevel(opening.Parent, supplied);
            }
            return false;
        }

        SupplyPaths PathsTo(ResolvedOpenProvider provider, ElaboratedPropertyScope opening)
        {
            if (_supplyPaths.TryGetValue(provider, out var known)) return known;
            var lasts = false;
            var paths = new List<Dependency[]>();
            var depth = pending.Count;
            foreach (var target in WrittenPaths(provider, opening))
            {
                Step();
                if (lasts = FixedPath(target, opening, openTarget: true)) break;
                if (target.OpenTargetHead() is not Expr.Resolve || opening.StaticContext is null) continue;
                if (FixesRoute(opening, target, chase: false))
                {
                    if (lasts = pending.Count == depth) break;
                    Keep(1 + pending.Count - depth);
                    var checks = new Dependency[pending.Count - depth];
                    for (var i = checks.Length - 1; i >= 0; i--) checks[i] = pending.Pop().Check;
                    paths.Add(checks);
                }
                else
                    Abandon(depth);
            }

            Keep(1);
            known = new(lasts, lasts ? [] : paths);
            _supplyPaths.Add(provider, known);
            return known;
        }

        // Selection counts providers by identity and keeps only the first spelling for diagnostics. With
        // open Ref, P both paths may lead to P now, but P still supplies the name if Ref changes. Group the
        // level's existing Q2 facts once by that same identity, without adding any provider to the selection.
        IEnumerable<Expr> WrittenPaths(ResolvedOpenProvider provider, ElaboratedPropertyScope opening)
        {
            if (provider.Written is not { } first) return [];
            if (opening.StaticContext?.Key is not { } scope || opening.Opens.Count <= opening.GetResolvedOpenProviders().Count)
                return [first];
            if (!(_providerPaths ??= []).TryGetValue(scope, out var paths))
            {
                var targets = operation.SourceOf(scope).Opens;
                Keep(targets.Count);
                _providerPaths.Add(scope, paths = targets.ToLookup(ProviderOf));
            }
            return ProviderOf(first) is { } identity ? paths[identity] : [first];

            StaticScopeKey? ProviderOf(Expr written)
            {
                _cancellationToken.ThrowIfCancellationRequested();
                var fact = operation.Read(StaticQueryKey.Project(StaticQueryKind.OpenProviders, scope,
                    StaticQueryProjection.OpenTarget, stratum: StaticCycleCheck.Formation, node: written));
                return fact.Data is StaticScopeKey[] { Length: 1 } keys
                    ? operation.Queries.Keys.ProviderScope(keys[0], operation.Queries.Resources, _cancellationToken)
                    : null;
            }
        }
    }

    /// <summary>
    /// Whether some <c>open</c> keeps supplying <paramref name="name"/> whatever the modules hold. Start at the nearest
    /// supplying level (<paramref name="supply"/>). A module takes no member from a written provider, so one fixed path to
    /// a provider at this level or farther out suffices. A module's own <c>open</c> can only put another provider before
    /// or beside it. A module can take away a supply that follows a reference it can undo (OD-D).
    /// </summary>
    private bool SupplyLasts(OpenNameSelection supply, string name)
        => !MayChange(supply.Level!, name, receiver: null, behindOpen: true, initialSupply: supply);

    /// <summary>
    /// Whether a list inferred farther out than <paramref name="opening"/>, the level whose opens decide
    /// <paramref name="name"/>, can gain the name. The owner walk finds a parameter on any level before it reads an
    /// <c>open</c> (RES-02), so the site then reads that parameter, however near its providers are. From the site to
    /// <paramref name="opening"/> no list is asked: the opens bind the name for those levels too, and a bound name joins no
    /// list (PAR-03). A farther <c>open</c>, a module's included, cannot displace the nearer providers by itself. It counts
    /// only through what a list can gain (<see cref="MayGain"/>). When only a farther supply lasts (<see cref="SupplyLasts"/>),
    /// it binds the name for every level inside it alike, so the lists asked from <paramref name="opening"/> are still enough.
    /// </summary>
    private bool FartherListMayGain(ElaboratedPropertyScope opening, string name)
    {
        for (var level = opening.Parent; level is not null && InClause(level) && !FixesList(level); level = level.Parent)
        {
            if (ParametersOf(level) == BindingSource.Inferred && MayGain(level, name, behindOpen: true)) return true;
        }

        return false;
    }

    // A written parameter or clause binder has a declaration even in the absence of all the unit's modules.
    // The collision walk carries this fact with the nearest parameter's span, and an inferred list the written text fixes
    // (FixedInferred, FixesList) as well. Detection has the owning level.
    internal enum BindingSource { Inferred, ParameterList, BranchPattern, FixedInferred }

    internal static bool Fixes(BindingSource source) => source is not BindingSource.Inferred;

    /// <summary>
    /// A verdict is fixed only if every lookup, declaration and optional receiver it reads is fixed by the
    /// written text. A diagnostic involving forwarding also reads the parameter bindings up to the family.
    /// </summary>
    internal bool Fixes(ElaboratedPropertyScope site, string name, NameRead read,
        in OpenNameSelection deciding = default, Expr? path = null, OwnedDeclaration? owned = null,
        bool readsBindings = false, bool readsSignature = true)
    {
        switch (read)
        {
            case NameRead.Binding:
                if (owned is not { } found || !found.TryGetParameter(out var binding)
                    || !Fixes(ParametersOf(binding)) && !FixesList(binding)) return false;
                break;
            case NameRead.Declaration:
                // A prelude name is on the owner walk too, and an opened member never shadows it (RES-02). What the path
                // leads to is read below.
                if (!ElaboratedScopeLookup.SelectOwnedDeclaration(site, name, ElaboratedScopeLookup.OwnParameterBindings.Instance)
                        .TryGetProperty(out _, out _)) return false;
                path ??= new Expr.Resolve(name);
                break;
            case NameRead.Unbound:
                if (ConsultsModule(site, upTo: null) || !FixesAbsentName(site, name)) return false;
                break;
            case NameRead.Opened when deciding.Level is { } opening:
                if (ConsultsModule(site, opening) || FartherListMayGain(opening, name)) return false;
                break;
            case NameRead.Supplied when deciding.Level is { } first:
                if (!SupplyLasts(deciding, name) || FartherListMayGain(first, name)) return false;
                break;
            case NameRead.Reserved:
                break;
            default:
                return false;
        }

        if (path is not null)
        {
            if (!FixedPathTo(path, site, openTarget: read == NameRead.Declaration, out var end, out var endLevel)) return false;
            // A declaration's verdict reads the parameters of what the path leads to.
            if (read == NameRead.Declaration && readsSignature && end is not null && !FixesSignature(end, endLevel!)) return false;
        }

        return !readsBindings || FixesBindings(site);
    }

    /// <summary>
    /// Whether the parameters of <paramref name="value"/>, declared at <paramref name="declaring"/>, are fixed: a declaration
    /// outside the clause is the program's (a prelude one included); one the clause writes has its written list, a clause
    /// family's patterns, or an inferred list no module can reach (<see cref="FixesWritten"/>). A body the facts do not
    /// know (one elaboration made) is the clause's when its level is.
    /// </summary>
    private bool FixesSignature(Algorithm value, ElaboratedPropertyScope declaring)
    {
        if (!_clause.TryGetBody(value, out _) && !InClause(declaring)) return true;
        return value is Algorithm.Conditional or Algorithm.User { HasExplicitParameterList: true } || FixesWritten(value, declaring);
    }

    // Every level of the clause from the site up binds what the written text gives it.
    private bool FixesBindings(ElaboratedPropertyScope site)
    {
        for (var level = site; InClause(level); level = level.Parent!)
        {
            if (!Fixes(ParametersOf(level)) && !FixesList(level)) return false;
        }

        return true;
    }

    /// <summary>
    /// Whether the parameter list <paramref name="site"/> infers — and every list it can read, those of the levels around
    /// it up to the clause — is one no module of the clause can change: no level from the site up to the clause holds an
    /// <c>open</c> that may be a module's, and no inferring one reads, at any depth, a load directive or a module name. A
    /// module changes an inferred list only by supplying a name a body reads (through an <c>open</c> on its chain), or by
    /// changing what a name the body reads denotes — whether an edge selects a member or falls back to a name, or which
    /// parameters a callee forwards — and every such name is a module name.
    /// </summary>
    internal bool FixesList(ElaboratedPropertyScope site)
    {
        if (_fixedLists.TryGetValue(site, out var known)) return known;
        var fixedList = true;
        for (var level = site; level is not null && InClause(level); level = level.Parent)
        {
            if (!_clause.TryGetBody(level.OwnerAlgorithm, out var facts) || facts.OpensModule
                || facts.Reaches && ParametersOf(level) == BindingSource.Inferred)
            {
                fixedList = false;
                break;
            }
        }

        _fixedLists[site] = fixedList;
        return fixedList;
    }

    /// <summary>
    /// The syntactic form of <see cref="FixesList"/>, for a walk that keeps no levels: <paramref name="chain"/> holds every
    /// body from the clause's body down to the one asked, each with whether its parameters are closed (a written list or a
    /// clause branch, which infer nothing).
    /// </summary>
    internal bool FixesChain(IReadOnlyList<(Algorithm Body, bool Closed)> chain)
    {
        foreach (var (body, closed) in chain)
        {
            if (!_clause.TryGetBody(body, out var facts) || facts.OpensModule || facts.Reaches && !closed) return false;
        }

        return chain.Count > 0;
    }

    /// <summary>
    /// Whether what a declaration of the clause gives a verdict — its members, which its text writes, and its parameter
    /// lists and those of what it declares — is fixed: its text reaches no module, and the lists of the levels it is
    /// declared in are fixed (<see cref="FixesList"/>).
    /// </summary>
    internal bool FixesWritten(Algorithm value, ElaboratedPropertyScope declaring)
        => _clause.TryGetBody(value, out var facts) && !facts.Reaches && FixesList(declaring);

    /// <summary>
    /// Whether what the receiver <paramref name="receiver"/> of an edge written at <paramref name="site"/> is statically —
    /// a written structure, a parameter, a literal — is fixed: it reads no module name and no directive, and the lists
    /// around the site are fixed, so none of its names can become or stop being a parameter.
    /// </summary>
    internal bool FixesReceiver(ElaboratedPropertyScope site, Expr receiver)
        => FixesList(site) && !_clause.ReadsModule(receiver, _cancellationToken);

    /// <summary>
    /// The structure the written text gives <paramref name="value"/>, a body the clause writes (an inline <c>open</c> block
    /// included) declared at <paramref name="declaring"/>, for an <c>open</c> target the completed facts of the provisional
    /// text hold no view of: the body itself when it is no reference, will become none whatever the modules hold, and is no
    /// load and no module (every non-reference is itself, OD-C), whose members and their visibility are the written ones
    /// (<see cref="WrittenProvider"/>), with the level that declares it. A chain of references can reach such a body
    /// if every link is fixed. Otherwise the verdict waits. Where a target leads through such bodies is fixed (<see cref="FixesUnresolvedTarget"/>,
    /// <see cref="FixesDeclaration"/>), so the verdict is too.
    /// </summary>
    internal (Algorithm Structure, ElaboratedPropertyScope Level)? WrittenStructure(Algorithm value, ElaboratedPropertyScope declaring)
    {
        if (!_clause.TryGetBody(value, out _)) return null;
        var (structure, level) = (value, declaring);
        return WrittenProvider(ref structure, ref level) && structure is not Algorithm.Alias ? (structure, level) : null;
    }

    /// <summary>
    /// Whether <paramref name="level"/> is written in the clause: below the family's level, or in an inline <c>open</c> block
    /// the clause writes, which is a region at the prelude. A loaded module's body is never the clause's: the clause's own
    /// modules are not loaded before it is selected.
    /// </summary>
    private bool InClause(ElaboratedPropertyScope level)
    {
        for (var at = level; at is not null; at = at.Parent)
        {
            if (_around.Contains(Identity(at))) return !ReferenceEquals(at, level);
            if (at.IsModuleLevel) return false;
        }

        return false;
    }

    /// <summary>
    /// Whether a lookup from <paramref name="site"/> that reads the opens of each level up to <paramref name="upTo"/> (every
    /// level when null) may meet an <c>open</c> a module of the clause supplies. The opens of a level around the clause are
    /// the program's, resolved before the clause's modules are known.
    /// </summary>
    private bool ConsultsModule(ElaboratedPropertyScope site, ElaboratedPropertyScope? upTo)
    {
        for (var level = site; level is not null && InClause(level); level = level.Parent)
        {
            if (OpensModule(level)) return true;
            if (ReferenceEquals(level, upTo)) return false;
        }

        return false;
    }

    // Whether one of the level's own opens may be a module's. Each target is read once, whatever names are asked below the level.
    private bool OpensModule(ElaboratedPropertyScope level)
    {
        if (level.OwnerAlgorithm is not { Opens.Count: > 0 } owner) return false;
        if (_moduleOpens.TryGetValue(level, out var known)) return known;
        known = owner.Opens.Any(target => !FixedPath(target, level, openTarget: true));
        _moduleOpens.Add(level, known);
        return known;
    }

    /// <summary>
    /// Whether the written text fixes where <paramref name="path"/>, written at <paramref name="level"/>, leads: its head is
    /// an inline block, a literal, or a name the owner walk finds (an <c>open</c> target's from the levels that enclose the
    /// target), and each step a member the body reached so far declares. An
    /// <c>open</c> target whose head no level declares, or whose step a body of the clause does not declare, is refused
    /// whatever the modules hold, so it is fixed and provides nothing. Not fixed when the path may lead to a module: a load
    /// directive or value of the clause, a parameter, or a body that is, or will become, a reference, whose target the
    /// written text does not show.
    /// </summary>
    private bool FixedPath(Expr path, ElaboratedPropertyScope level, bool openTarget)
        => FixedPathTo(path, level, openTarget, out _, out _);

    // The same, with where a fixed path leads: the provider and the level it is declared at; null when it leads nowhere (a
    // missing head or step, which provides nothing) or to a literal.
    private bool FixedPathTo(Expr path, ElaboratedPropertyScope level, bool openTarget,
        out Algorithm? end, out ElaboratedPropertyScope? endLevel)
    {
        (end, endLevel) = (null, null);
        level.StaticContext?.Operation.Queries.Observations?.RecordFixedVerdictPathRead();
        Algorithm value;
        ElaboratedPropertyScope at;
        switch (openTarget ? path.OpenTargetHead(out var steps) : path.UnwrapGraceOperand().OpenTargetHead(out steps))
        {
            case Expr.AlgorithmExpr(var block):
                (value, at) = (block, openTarget ? ElaboratedScopeLookup.OpenBlockHeadLevel(level) : level);
                // An inline open block is a region of the clause at the prelude: its body level is the clause's, and the
                // members it declares are its written ones.
                if (openTarget && !InClause(at) && !_clause.TryGetBody(block, out _)) return steps.Count == 0;
                break;
            case Expr.Resolve(var name):
                var owned = ElaboratedScopeLookup.SelectOwnedDeclaration(level, name, ElaboratedScopeLookup.OwnParameterBindings.Instance);
                if (owned.TryGetProperty(out var declaring, out var hit))
                {
                    (value, at) = (hit.Property.Value, declaring);
                    break;
                }

                // A target head no level declares names nothing (a head resolves through no open).
                return openTarget && owned.Kind == OwnedDeclarationKind.None;
            // A literal receiver has only the members its kind gives it.
            case Expr.Num or Expr.StringLiteral or Expr.BoolLiteral when !openTarget && steps.Count == 0:
                return true;
            default:
                return false;
        }

        foreach (var step in steps)
        {
            if (!WrittenProvider(ref value, ref at)) return false;
            if (ElaboratedScopeLookup.TryLookupProperty(value, step) is not { } member) return openTarget;
            (value, at) = (member.Property.Value, ElaboratedScopeLookup.BodyLevelOf(value, at));
        }

        if (!WrittenProvider(ref value, ref at, dotReceiver: !openTarget)) return false;
        (end, endLevel) = (value, at);
        return true;
    }

    // A transparent reference may hide an opened name, so a chain of references leads where the written text fixes only when
    // the owner walk finds every link's target without consulting an open and either every link is outside the clause
    // or all its modules are isolated in unread holders. Otherwise an in-clause link waits. OD-D decides whether it
    // is a reference at all by a chase that can read what a module supplies anywhere in
    // the clause (`Ref = P`, `P = { public Q = 42 ⏎ F }`, `F = { open G.R ⏎ X }`: whether `F`'s `X` leads back to `Ref`
    // can depend on a name the module supplies elsewhere, and a chase that returns forms no alias, so `open Ref` provides
    // nothing). A body of the clause that may become a reference when a module supplies the name its one row reads waits
    // too (MayBecomeReference). A reference to an opened name, a member path, a load or a module waits.
    private bool WrittenProvider(ref Algorithm value, ref ElaboratedPropertyScope at, bool dotReceiver = false)
    {
        HashSet<Algorithm>? seen = null;
        while (!value.IsModuleRoot && !IsLoadValue(value))
        {
            if (ReferenceEquals(ElaboratedScopeLookup.StaticReceiverStructure(value), value)) return !MayBecomeReference(value, at);
            // The scope-free view sees a possible reference in a raw row such as A = x. For a dot receiver,
            // Q7 can already have settled A's own inputs, even before detection visits A. A fixed own input
            // rules out a transparent reference. The caller still has to establish a certain fallback.
            // An open target and a forwarded name do not ask this. They keep their own checks.
            if (dotReceiver && value is Algorithm.User && at.StaticContext is { } context && FixesSignature(value, at)
                && context.Operation.Read(StaticQueryKey.Inputs(context.Operation.ContextOf(context.Key, value)))
                    is { Kind: StaticFactKind.Inputs, Data: string[] { Length: > 0 } })
                return true;
            if (InClause(at) && !_clause.UnusedHoldersOnly || !(seen ??= new(ReferenceEqualityComparer.Instance)).Add(value)) return false;
            var target = value is Algorithm.Alias alias ? alias.Target : value.Output[0];
            // A name only the semantic prelude declares (`load`) is no provider a reference can reach (MOD-03).
            if (target.UnwrapGraceOperand() is not Expr.Resolve(var name)
                || !ElaboratedScopeLookup.SelectOwnedDeclaration(at, name, ElaboratedScopeLookup.OwnParameterBindings.Instance)
                    .TryGetProperty(out var declaring, out var hit)
                || declaring.Parent is null && BuiltinRegistry.IsSemanticPreludeOnlyName(name)) return false;
            (value, at) = (hit.Property.Value, declaring);
        }

        return false;
    }

    // A body of the clause whose one written row reads a name or a member link, with no list, declaration or open of its own,
    // is a transparent reference once that name resolves: provisionally it may read a parameter its list infers (`Tmp =
    // LOAD`), which a module that supplies `LOAD` makes a reference to the module's declaration (PAR-03). Its structure is
    // fixed only when its list is (FixesSignature). A block written in braces is no transparent reference, and a body
    // outside the clause was decided before any module of it is known.
    private bool MayBecomeReference(Algorithm value, ElaboratedPropertyScope at)
        => value is Algorithm.User { IsWrittenBlock: false, HasExplicitParameterList: false, IsSyntheticDeconstructionPlumbing: false, IsModuleRoot: false } user
            && user.Properties.Count == 0 && user.Opens.Count == 0 && user.Output.Count == 1
            && user.Output[0].UnwrapGraceOperand() is Expr.Resolve or Expr.Param or Expr.DotCall { Args: null }
            && AstHelpers.WrittenRows(user).Count == 1
            && !FixesSignature(value, at);

    // A level's key in the admitting operation, or the level itself.
    private static object Identity(ElaboratedPropertyScope level) => (object?)level.StaticContext?.Key ?? level;

    // A load directive written as a body's one row: a module the clause loads as a value.
    private static bool IsLoadValue(Algorithm value) => ModuleLoader.IsModuleHolderDefinition(value);

    // A level binds what its clause pattern binds (a level the operation built, or one a later pass built over the completed
    // facts, knows the pattern by its key), or what its written parameter list declares.
    private static BindingSource ParametersOf(ElaboratedPropertyScope binding)
        => binding.BranchPattern is not null || binding.StaticContext?.Key.BindingRegion is not null
            || binding.CompletedContext?.Key.BindingRegion is not null
            ? BindingSource.BranchPattern : ParametersOf(binding.OwnerAlgorithm);

    internal static BindingSource ParametersOf(Algorithm? owner)
        => owner is { HasExplicitParameterList: true } ? BindingSource.ParameterList : BindingSource.Inferred;
}
