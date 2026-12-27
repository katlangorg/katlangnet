namespace KatLang;

internal sealed partial class StaticStructureQueries
{
    /// <summary>
    /// A namespace certificate's record count (<paramref name="live"/> + <paramref name="temporary"/> +
    /// <paramref name="extra"/>), held in a 32-bit integer: above <see cref="int.MaxValue"/> it is refused by a FIXED
    /// ceiling (<see cref="StaticQueryBoundKind.CertificateStorage"/>) that neither the program's size nor the envelope
    /// moves. The ceiling is a guard that is never reached: a certificate charges every count to the callback graph's
    /// entry bound (<see cref="StaticQueryReader{TKey, TValue}.ChargeAuxiliary"/>) before it adds a record, and that
    /// bound, <see cref="StaticQueryLimits.MaxEntries"/> less the operation's entries (at least the running one)
    /// and any suspended callback's records, is
    /// below it: under 1,048,576 on an admitted operation (one entry per KiB of the 1-GiB envelope at most), and at most
    /// <see cref="int.MaxValue"/> − 1 for any limits, so a certificate never holds more records than that and its next
    /// count is at most <see cref="int.MaxValue"/>.
    /// </summary>
    internal static int NamespaceCertificateTotal(int live, int temporary, int extra)
    {
        var total = (long)live + temporary + extra;
        if (total > int.MaxValue)
            throw new StaticQueryLimitExceededException("The namespace certificate exceeded its storage bound.", StaticQueryBoundKind.CertificateStorage);
        return (int)total;
    }

    /// <summary>
    /// A closed conservative graph certificate for an observer, never a selected identity or OD-D verdict.
    /// Each local equation is positive set union. Its complete least closure conservatively retains every
    /// member-bearing endpoint and blocking failure. A presence certificate also retains an empty earlier view
    /// of its own provider. This is not a complete target-identity domain. Only after quiescence may
    /// the observer prove absence/participation. Ordinary engine lower bounds prune alternatives conclusively;
    /// Unknown expands them. No speculative Follow, Boolean assignments or incomplete cycle-cut cache.
    /// </summary>
    private sealed class NamespaceCertificate(StaticStructureQueries queries, StaticQueryReader<StaticQueryKey, StaticFact> reader)
    {
        private sealed class Outcomes
        {
            internal readonly HashSet<StaticScopeKey> Scopes = new(ReferenceEqualityComparer.Instance);
            internal bool Runtime;
            internal bool Failure;
            internal bool Unresolved;
        }

        private sealed class Node(StaticQueryKey key)
        {
            internal StaticQueryKey Key = key;
            internal readonly Outcomes Value = new();
            internal readonly HashSet<Node> Readers = [];
            internal readonly HashSet<Node> Dependencies = [];
            internal bool Queued;
        }

        private readonly Dictionary<StaticQueryKey, Node> _nodes = [];
        private readonly Queue<Node> _pending = [];
        private Node? _running;
        private int _liveEntries;
        private int _temporaryEntries;
        private StaticScopeKey? _preservedProvider;
        // The body whose OD-B exemption NonRuntimeReceiver decides; null in every other certificate.
        private StaticScopeKey? _excludedInference;

        private int Total(int extra = 0) => NamespaceCertificateTotal(_liveEntries, _temporaryEntries, extra);
        private void Work() => reader.ChargeAuxiliary(Total());
        private void Admit()
        {
            reader.ChargeAuxiliary(Total(1));
            _liveEntries++;
        }
        private void Temporary()
        {
            reader.ChargeAuxiliary(Total(1));
            _temporaryEntries++;
        }
        private Outcomes NewOutcomes()
        {
            Temporary();
            return new();
        }
        private void Add(Outcomes result, StaticScopeKey scope)
        {
            Work();
            if (result.Scopes.Contains(scope)) return;
            Temporary();
            result.Scopes.Add(scope);
        }

        private void Include(Outcomes result, Outcomes other)
        {
            foreach (var scope in other.Scopes) Add(result, scope);
            result.Runtime |= other.Runtime;
            result.Failure |= other.Failure;
            result.Unresolved |= other.Unresolved;
        }

        private void Own(Outcomes result, StaticScopeKey scope, bool open)
        {
            Work();
            // Presence also observes a prior view of the same provider: an empty first namespace hides a
            // later view's name. Other empty namespaces contribute no members to a certificate.
            var members = queries.ContextOf(scope).Members;
            if ((open ? members.HasPublicMembers : members.HasMembers) || (open && IsPreservedProvider(scope)))
                Add(result, scope);
        }

        private bool IsPreservedProvider(StaticScopeKey scope)
            => _preservedProvider is { } identity && ReferenceEquals(identity.Declaration, scope.Declaration)
                && ReferenceEquals(identity, queries.Keys.ProviderScope(scope, queries.Resources, queries.OperationToken));

        private static StaticQueryKey Namespace(StaticScopeKey scope, StaticCycleCheck stratum, bool open)
            => Project(StaticQueryKind.TargetWalk, scope, open ? StaticQueryProjection.OpenStructure : StaticQueryProjection.Default, stratum: stratum);
        private static StaticQueryKey Expression(StaticScopeKey scope, Expr expression, StaticCycleCheck stratum, bool direct)
            => Project(StaticQueryKind.TargetWalk, scope, direct ? StaticQueryProjection.OpenRowTarget : StaticQueryProjection.RowTarget, stratum: stratum, node: expression);
        // A transparent reference's OWN target path inside an open structure: the stratified walk of a written
        // open path, selecting DECLARED members (DirectPath's runtimeParameter arm; Lean openNavigateWith). Its
        // receivers are read by the open structure, but one that declares only private members still leads
        // to the provider, so it is retained (MOD-03).
        private static StaticQueryKey ReferencePath(StaticScopeKey scope, Expr expression, StaticCycleCheck stratum)
            => Project(StaticQueryKind.TargetWalk, scope, StaticQueryProjection.OpenReferencePath, stratum: stratum, node: expression);
        private static StaticQueryKey ReferenceReceiver(StaticScopeKey scope, StaticCycleCheck stratum)
            => Project(StaticQueryKind.TargetWalk, scope, StaticQueryProjection.OpenReferenceReceiver, stratum: stratum);
        private static StaticQueryKey ReceiverKey(StaticScopeKey scope, Expr expression, StaticCycleCheck stratum)
            => Project(StaticQueryKind.TargetWalk, scope, StaticQueryProjection.Receiver, stratum: stratum, node: expression);

        private Node NodeOf(StaticQueryKey key)
        {
            if (_nodes.TryGetValue(key, out var found)) return found;
            Admit();
            var node = new Node(key);
            _nodes.Add(key, node);
            Schedule(node);
            return node;
        }

        private void Schedule(Node node)
        {
            if (node.Queued) return;
            node.Queued = true;
            _pending.Enqueue(node);
        }

        private Outcomes Read(StaticQueryKey key)
        {
            Work();
            var node = NodeOf(key);
            if (!_running!.Dependencies.Contains(node))
            {
                Admit();
                _running.Dependencies.Add(node);
                node.Readers.Add(_running);
            }
            return node.Value;
        }

        private Outcomes Solve(StaticQueryKey root)
        {
            var result = NodeOf(root);
            while (_pending.TryDequeue(out var node))
            {
                Work();
                node.Queued = false;
                _running = node;
                _temporaryEntries = 0;
                var next = Evaluate(node.Key);
                var changed = false;
                foreach (var scope in next.Scopes)
                {
                    Work();
                    if (node.Value.Scopes.Contains(scope)) continue;
                    Admit();
                    node.Value.Scopes.Add(scope);
                    changed = true;
                }
                if (next.Runtime && !node.Value.Runtime) { node.Value.Runtime = true; changed = true; }
                if (next.Failure && !node.Value.Failure) { node.Value.Failure = true; changed = true; }
                if (next.Unresolved && !node.Value.Unresolved) { node.Value.Unresolved = true; changed = true; }
                _temporaryEntries = 0;
                if (changed) foreach (var dependent in node.Readers) { Work(); Schedule(dependent); }
            }
            _running = null;
            return result.Value;
        }

        internal StaticFact OpenAbsence(StaticScopeKey scope, Expr? target, string? name, StaticCycleCheck stratum)
        {
            var outcomes = Solve(Project(StaticQueryKind.OpenProviders, scope, StaticQueryProjection.OpenTarget, stratum: stratum, node: target));
            if (outcomes.Unresolved) return StaticFact.Unknown;
            foreach (var provider in outcomes.Scopes)
            {
                Work();
                var members = queries.ContextOf(provider).Members;
                if (name is null ? members.HasPublicMembers : members.Public(name) is not null)
                    return name is null ? new(StaticFactKind.NamespaceCoverage) : StaticFact.Unknown;
            }
            return StaticFact.Yes;
        }

        /// <summary>
        /// A conclusive provider with this public name guarantees presence unless an earlier view of the SAME
        /// language provider can hide it with a namespace that lacks the name. This proves presence only, never
        /// the first view or a member binding. Unknown successors are explored by the same closed certificate.
        /// A settled earlier target supplies its exact provider directly. An unsettled target's graph also retains
        /// a view with an empty public namespace when it could be the provider whose presence is being certified.
        /// </summary>
        internal StaticFact PreservedOpenPresence(StaticScopeKey scope, int index, string name, StaticCycleCheck stratum)
        {
            var opens = queries.ContextOf(scope).Body.Opens;
            var exact = reader.Read(Project(StaticQueryKind.OpenProviders, scope, StaticQueryProjection.OpenTarget, stratum: stratum, node: opens[index]));
            if (exact.Data is not StaticScopeKey[] { Length: 1 } current || queries.ContextOf(current[0]).Members.Public(name) is null)
                return StaticFact.Unknown;
            _preservedProvider = queries.Keys.ProviderScope(current[0], queries.Resources, queries.OperationToken);
            for (var i = 0; i < index; i++)
            {
                Work();
                var target = Project(StaticQueryKind.OpenProviders, scope, StaticQueryProjection.OpenTarget, stratum: stratum, node: opens[i]);
                var settled = queries.SettledOpenTargetReuseForTesting ? reader.Read(target) : StaticFact.Unknown;
                if (!settled.IsUnknown)
                {
                    foreach (var provider in (StaticScopeKey[])settled.Data!)
                    {
                        Work();
                        if (HidesName(provider, name)) return StaticFact.Unknown;
                    }
                    continue;
                }
                var alternatives = Solve(target);
                if (alternatives.Unresolved) return StaticFact.Unknown;
                foreach (var provider in alternatives.Scopes)
                {
                    Work();
                    if (HidesName(provider, name)) return StaticFact.Unknown;
                }
            }
            return StaticFact.Yes;
        }

        // An earlier view of the provider identity whose public namespace lacks the name.
        private bool HidesName(StaticScopeKey provider, string name)
            => IsPreservedProvider(provider) && queries.ContextOf(provider).Members.Public(name) is null;

        // A participating fallback can still be exempt from inference (OD-B). In a cycle we
        // can rule out that exemption without selecting a particular declaration or namespace.
        // OD-B is decided from pre-existing ownership, so this graph reads no input of the asking body (see SkipsInput).
        internal StaticFact NonRuntimeReceiver(StaticScopeKey scope, Expr receiver)
        {
            _excludedInference = scope;
            var outcomes = Solve(ReceiverKey(scope, receiver, StaticCycleCheck.Formation));
            return outcomes.Runtime || outcomes.Unresolved ? StaticFact.Unknown : StaticFact.Yes;
        }

        internal StaticFact FallbackParticipation(StaticScopeKey scope, Expr.DotCall edge)
        {
            var outcomes = Solve(ReceiverKey(scope, edge.Target, StaticCycleCheck.Formation));
            if (outcomes.Failure || outcomes.Unresolved) return StaticFact.Unknown;
            foreach (var receiver in outcomes.Scopes)
            {
                Work();
                var members = queries.ContextOf(receiver).Members;
                if (members.Declared(edge.Name) is not null || members.IsBranchOnly(edge.Name)) return StaticFact.Unknown;
            }
            // Runtime is MAY, a static miss ALWAYS: both participate, without selecting either exact Q5 value.
            return StaticFact.Yes;
        }

        private Outcomes Evaluate(StaticQueryKey key) => key.Kind switch
        {
            StaticQueryKind.Binding => Binding(key),
            StaticQueryKind.OpenProviders => Providers(key),
            StaticQueryKind.TargetWalk when key.Projection == StaticQueryProjection.Receiver => Receiver(key),
            StaticQueryKind.TargetWalk when key.Node is not null => Targets(key),
            _ => Structure(key),
        };

        /// <summary>
        /// Whether OD-B's certificate passes a level's candidate input of a name without reading it. It reads no input
        /// of the body it decides: that body's candidate inference is no pre-existing ownership, so its name is looked up
        /// past it, as its inference binding is. Nor does a reference walk read the inputs of the body it starts in. Only
        /// that body's own row starts a walk there (the asking body's receiver aside), and the row is expanded only as a
        /// reference, which has no inputs: a body with inputs keeps its own structure, which is already counted.
        /// </summary>
        private bool SkipsInput(StaticQueryKey key, StaticScopeKey at)
            => _excludedInference is { } excluded && (ReferenceEquals(at, excluded)
                || (key.Projection == StaticQueryProjection.Default && ReferenceEquals(at, key.Scope)));

        private Outcomes Binding(StaticQueryKey key)
        {
            var result = NewOutcomes();
            var fact = reader.Read(key);
            if (fact.Kind == StaticFactKind.Declaration)
            {
                Add(result, queries.BodyIn(fact.Scope!, fact.Property!.Value));
                return result;
            }
            if (fact.Kind is StaticFactKind.Parameter or StaticFactKind.Missing) { result.Runtime = true; return result; }
            if (fact.Kind == StaticFactKind.Ambiguous) { result.Failure = true; return result; }
            var direct = key.Projection is StaticQueryProjection.OpenHeadBinding or StaticQueryProjection.OpenReferenceHeadBinding;
            for (var at = key.Scope; at is not null; at = queries.ContextOf(at).Parent)
            {
                Work();
                var context = queries.ContextOf(at);
                var phantom = key.Projection == StaticQueryProjection.OpenHeadBinding && ReferenceEquals(at, queries.Root);
                if (!phantom && context.WrittenParameters.Contains(key.Name!)) { result.Runtime = true; return result; }
                if (context.Members.Declared(key.Name!) is { } property)
                {
                    Add(result, queries.BodyIn(at, property.Value));
                    return result;
                }
                if (!phantom && context.Infers && context.Syntax.Uses.ContainsKey(key.Name!) && !SkipsInput(key, at))
                {
                    var input = reader.Read(StaticQueryKey.IsInput(at, key.Name!));
                    if (input.Kind != StaticFactKind.No) result.Runtime = true;
                    if (input.Kind == StaticFactKind.Yes) return result;
                }
            }
            if (direct) return result;
            for (var at = key.Scope; at is not null; at = queries.ContextOf(at).Parent)
            {
                Work();
                Temporary();
                var providers = new HashSet<StaticScopeKey>(ReferenceEqualityComparer.Instance);
                foreach (var open in queries.ContextOf(at).Body.Opens)
                {
                    Work();
                    var alternatives = Read(Project(StaticQueryKind.OpenProviders, at, StaticQueryProjection.OpenTarget, stratum: key.Stratum, node: open));
                    result.Unresolved |= alternatives.Unresolved;
                    foreach (var provider in alternatives.Scopes)
                    {
                        Work();
                        if (queries.ContextOf(provider).Members.Public(key.Name!) is not { } member) continue;
                        var identity = queries.Keys.ProviderScope(provider, queries.Resources, queries.OperationToken);
                        if (!providers.Contains(identity)) { Temporary(); providers.Add(identity); }
                        Add(result, queries.BodyIn(provider, member.Value));
                    }
                }
                // Conservatively retain ambiguity too, even if different possible providers are exclusive.
                if (providers.Count > 1) result.Failure = true;
            }
            return result;
        }

        private Outcomes Structure(StaticQueryKey key)
        {
            var result = NewOutcomes();
            var referenceReceiver = key.Projection == StaticQueryProjection.OpenReferenceReceiver;
            var open = referenceReceiver || key.Projection == StaticQueryProjection.OpenStructure;
            var fact = reader.Read(referenceReceiver ? Namespace(key.Scope, key.Stratum, open: true) : key);
            if (fact.Kind == StaticFactKind.Structure) { Own(result, fact.Scope!, open && !referenceReceiver); return result; }
            // OpenProviders keeps the direct target itself for a refused open-structure walk.
            if (fact.Kind == StaticFactKind.Refused && open && IsPreservedProvider(key.Scope)) Add(result, key.Scope);
            if (fact.Kind == StaticFactKind.Runtime) { result.Runtime = true; return result; }
            if (!fact.IsUnknown) return result;
            Own(result, key.Scope, open && !referenceReceiver); // eligibility failure, calculation and OD-D refusal all keep own structure
            var context = queries.ContextOf(key.Scope);
            if (context.Body is Algorithm.Alias { ResolvedTargetCell.IsPending: true } or Algorithm.Alias { ResolvedStructureCell.IsPending: true })
            {
                result.Unresolved = true;
                return result;
            }
            if (!queries.IsExpandable(context)) return result; // carriers/modules/closed bodies never inherit members
            var inputs = queries.NoInputs(context, reader);
            if (inputs.Kind == StaticFactKind.No) return result;
            var row = queries.WrittenReferenceRow(context)!;
            var targets = Read(open ? ReferencePath(key.Scope, row, key.Stratum) : Expression(key.Scope, row, key.Stratum, direct: false));
            result.Unresolved |= targets.Unresolved;
            if (!open) result.Runtime |= targets.Runtime;
            foreach (var target in targets.Scopes)
            {
                Work();
                Include(result, Read(referenceReceiver ? ReferenceReceiver(target, key.Stratum) : Namespace(target, key.Stratum, open)));
            }
            return result;
        }

        private Outcomes Providers(StaticQueryKey key)
        {
            var result = NewOutcomes();
            if (key.Node is null)
            {
                foreach (var target in queries.ContextOf(key.Scope).Body.Opens)
                {
                    Work();
                    Include(result, Read(Project(StaticQueryKind.OpenProviders, key.Scope, StaticQueryProjection.OpenTarget,
                        stratum: key.Stratum, node: target)));
                }
                return result;
            }
            var exact = reader.Read(key);
            if (!exact.IsUnknown)
            {
                foreach (var scope in (StaticScopeKey[])exact.Data!) Own(result, scope, open: true);
                return result;
            }
            var targets = Read(Expression(key.Scope, key.Node!, key.Stratum, direct: true));
            result.Unresolved |= targets.Unresolved;
            foreach (var target in targets.Scopes)
            {
                Work();
                Include(result, Read(Namespace(target, key.Stratum, open: true)));
            }
            return result;
        }

        private Outcomes Targets(StaticQueryKey key)
        {
            var expression = key.Node!.UnwrapGraceOperand();
            var referencePath = key.Projection == StaticQueryProjection.OpenReferencePath;
            var direct = referencePath || key.Projection == StaticQueryProjection.OpenRowTarget;
            if (expression is Expr.Resolve(var name))
                return Read(Project(StaticQueryKind.Binding, key.Scope,
                    referencePath ? StaticQueryProjection.OpenReferenceHeadBinding
                        : direct ? StaticQueryProjection.OpenHeadBinding : StaticQueryProjection.Default, name, key.Stratum));
            var result = NewOutcomes();
            if (expression is Expr.Param) { result.Runtime = true; return result; }
            if (expression is Expr.AlgorithmExpr(var body))
            {
                Add(result, queries.BodyIn(direct ? queries.Keys.Root : key.Scope, body));
                return result;
            }
            if (expression is not Expr.DotCall { Args: null } edge) return result;
            Outcomes receivers;
            if (direct)
            {
                receivers = NewOutcomes();
                var targets = Read(referencePath ? ReferencePath(key.Scope, edge.Target, key.Stratum)
                    : Expression(key.Scope, edge.Target, key.Stratum, direct: true));
                receivers.Unresolved |= targets.Unresolved;
                foreach (var target in targets.Scopes)
                    Include(receivers, Read(referencePath ? ReferenceReceiver(target, key.Stratum) : Namespace(target, key.Stratum, open: true)));
            }
            else receivers = Read(ReceiverKey(key.Scope, edge.Target, key.Stratum));
            result.Runtime = receivers.Runtime;
            result.Unresolved |= receivers.Unresolved;
            if (!direct && edge.UsesDotAlgorithmIntrinsic()) result.Runtime = true;
            foreach (var receiver in receivers.Scopes)
            {
                Work();
                var members = queries.ContextOf(receiver).Members;
                // A written open step selects a public member; a reference's own target path a declared one.
                var member = direct && !referencePath ? members.Public(edge.Name) : members.Declared(edge.Name);
                if (member is not null) Add(result, queries.BodyIn(receiver, member.Value));
                else if (!direct && edge.UsesDotAlgorithmIntrinsic()) result.Runtime = true;
            }
            return result;
        }

        private Outcomes Receiver(StaticQueryKey key)
        {
            var fact = reader.Read(key);
            var result = NewOutcomes();
            if (fact.Kind == StaticFactKind.Structure) { Own(result, fact.Scope!, open: false); return result; }
            if (fact.Kind == StaticFactKind.Runtime) { result.Runtime = true; return result; }
            if (fact.Kind == StaticFactKind.Failure) { result.Failure = true; return result; }
            if (!fact.IsUnknown) return result;
            var expression = key.Node!.UnwrapGraceOperand();
            if (expression is Expr.Param) { result.Runtime = true; return result; }
            if (expression is Expr.AlgorithmExpr(var body)) { Own(result, queries.BodyIn(key.Scope, body), open: false); return result; }
            if (expression is Expr.Resolve(var name))
            {
                var binding = Read(Project(StaticQueryKind.Binding, key.Scope, StaticQueryProjection.Default, name, key.Stratum));
                result.Runtime = binding.Runtime;
                result.Failure = binding.Failure;
                result.Unresolved |= binding.Unresolved;
                foreach (var target in binding.Scopes) { Work(); Include(result, Read(Namespace(target, key.Stratum, open: false))); }
                return result;
            }
            if (expression is not Expr.DotCall { Args: null } edge) return result;
            var receivers = Read(ReceiverKey(key.Scope, edge.Target, key.Stratum));
            result.Runtime = receivers.Runtime;
            result.Failure = receivers.Failure;
            result.Unresolved |= receivers.Unresolved;
            foreach (var receiver in receivers.Scopes)
            {
                Work();
                var members = queries.ContextOf(receiver).Members;
                if (members.Declared(edge.Name) is { } member)
                    Include(result, Read(Namespace(queries.BodyIn(receiver, member.Value), key.Stratum, open: false)));
                else if (members.IsBranchOnly(edge.Name)) result.Failure = true;
            }
            return result;
        }
    }
}
