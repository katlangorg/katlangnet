namespace KatLang;

/// <summary>
/// THE JUDGMENT BEFORE SELECTION (owner decision of 2026-12-11, question 2 (c); MOD-10, RES-08): the reads of a clause
/// that loads a module which no module of the clause can change, judged over its written text before the program runs.
/// It is the never-passing case of the general rule of 2026-12-12, option (b), under which every pass reports the verdicts
/// of that text no module can change (<see cref="FixedVerdicts"/>); it keeps its own proof over the classified text.
/// </summary>
internal sealed partial class NeverPassingReadValidator
{
    // The clause whose written text is judged before it is selected; null everywhere else.
    private ClauseText? _clause;

    /// <summary>
    /// Judges the clause whose provisional body <paramref name="placeholder"/> is, before it is selected: its written text
    /// is walked like any body, under the chain the walk holds at its branch, and a read is reported only when no module of
    /// the clause can change its verdict. Its head is found by the owner walk, which consults no <c>open</c>; no step goes
    /// through an opened name or through a load value whose module the program has not loaded (one the clause writes, or a
    /// directive the program has not resolved); and every declaration whose access it checks is written outside the clause,
    /// where the program classified it (a body of a module the program has loaded included: its text is already there),
    /// or is one the clause writes whose requirements its written text fixes
    /// (<see cref="ClauseText"/>). Everything else waits for selection. Nothing is fetched, parsed or elaborated here.
    /// <para>The walk only collects the clause's paths and <c>open</c> lists, each with its site; they are judged here, in
    /// the order the walk met them, so what the clause's declarations require is worked out at the clause's own stack
    /// depth and never below the read that first asks for it. A clause nested in the text is part of it, loading or not: a
    /// loading one becomes a region of its own only when the body around it materializes, and is judged again then.</para>
    /// </summary>
    private void JudgeBeforeSelection(Algorithm placeholder, DeferredModuleRegion region)
    {
        var (scope, position) = (_scope, _position);
        var clause = new ClauseText(this, placeholder, region, _branchPattern, scope);
        _clause = clause;
        try
        {
            VisitAlgorithm(placeholder);
            foreach (var read in clause.Collected)
            {
                (_scope, _position) = (read.Site, read.Position);
                if (read.Path is { } path) JudgeValuePath(path.Head, path.Edges);
                else JudgeOpenTargets(read.Opens!);
            }
        }
        finally { (_clause, _scope, _position) = (null, scope, position); }
    }

    /// <summary>A load value: a module the program loaded, or a holder whose one written row is a <c>load</c> directive.</summary>
    private static bool IsLoadValue(Algorithm value) => value.IsModuleRoot || ModuleLoader.IsModuleHolderDefinition(value);

    /// <summary>
    /// THE WRITTEN TEXT OF A CLAUSE THAT LOADS A MODULE, read before the clause is selected, and what that text alone
    /// decides. It is read from the PROVISIONAL body the tree holds, elaborated as if the clause's modules were empty
    /// (<c>ImplicitArgumentResolver.ResolveProvisionalBranch</c>); nothing in the tree changes.
    /// <para>WHY A NAME THE OWNER WALK FINDS STAYS WHAT IT IS. A module enters the clause only through a <c>load</c>
    /// directive, as an <c>open</c> target or as a load value. An <c>open</c> supplies a name only where no level declares it
    /// (RES-02); inference makes a parameter only of a name nothing binds; and automatic forwarding passes on the bindings
    /// written names already have, never a parameter it adds and never an opened name (Q-04). So a name found at a written
    /// parameter, a clause binder or a declared property denotes the same declaration whatever the modules hold. An inferred
    /// parameter does not: a module may take a name out of a body's list, or bring one into it by changing which edge of the
    /// body falls back to a name.</para>
    /// <para>A DECLARATION THE CLAUSE WRITES IS FIXED when nothing it reads can change (<see cref="ClauseReads"/>). Its
    /// requirements are then those the program's one classification rule gives the written text
    /// (<see cref="PropertyExposureResolver.ClassifyProvisionalBranch"/>), the same when the clause materializes. Every other
    /// declaration is one a module may change, and a check on it waits.</para>
    /// <para>The analysis runs at most once per clause, at the first check that depends on it, and is charged to a ledger of
    /// its own, bounded like a materialization of the same text. Checks that need unresolved forwardings or depend on a
    /// body shared across multiple sites in a host tree wait for selection. A CHECK THE LEDGER STOPS DOES NOT WAIT (owner
    /// decision of 2027-01-01; MOD-10, RUN-03): whether a read is fixed is then unknown, which is no reason to admit the
    /// program. The refusal (<see cref="StaticQueryLimitExceededException"/>) leaves this judgment and stops the operation
    /// that asked for it, like a refusal of that operation's own ledger.</para>
    /// </summary>
    private sealed class ClauseText(NeverPassingReadValidator judge, Algorithm placeholder, DeferredModuleRegion region,
        Pattern? pattern, ElaboratedPropertyScope branchLevel)
    {
        // The declarations of the bodies the clause writes, as the walks enter or reach them.
        private readonly HashSet<object> _bodies = new(ReferenceEqualityComparer.Instance);
        private readonly Dictionary<Algorithm.Alias, (Algorithm Structure, ElaboratedScopeLookup.StaticStructureScope Scope)?> _references =
            new(ReferenceEqualityComparer.Instance);
        // The classification needs only the structures that open targets may provide. A judgment must additionally
        // prove each member crossed by a reference fixed. Never share results between the two walks.
        private readonly Dictionary<Algorithm.Alias, (Algorithm Structure, ElaboratedScopeLookup.StaticStructureScope Scope)?> _providers =
            new(ReferenceEqualityComparer.Instance);
        private bool? _sharesBodies;
        private bool _analyzed;
        private ClauseReads? _reads;

        /// <summary>One written path, or one <c>open</c> list, of the clause: its site, and the enclosing position the walk held there.</summary>
        public readonly record struct WrittenRead(ElaboratedPropertyScope Site, SourceSpan? Position,
            (Expr Head, List<Expr.DotCall> Edges)? Path, IReadOnlyList<Expr>? Opens);

        /// <summary>What the clause's text has to be judged for, in the order the walk met it.</summary>
        public readonly List<WrittenRead> Collected = [];

        /// <summary>Records that <paramref name="level"/>'s body is written in the clause.</summary>
        public ElaboratedPropertyScope Enter(ElaboratedPropertyScope level)
        {
            _bodies.Add(level.OwnerDeclaration);
            return level;
        }

        /// <summary>Records that the clause writes <paramref name="body"/>, a block that heads a path or an <c>open</c> target.</summary>
        public void Write(Algorithm body) => _bodies.Add(OpenProviderIdentity.DeclarationOf(body));

        /// <summary>Whether <paramref name="level"/> is a level of the clause's text: what it declares is the clause's.</summary>
        public bool Declares(ElaboratedPropertyScope level) => _bodies.Contains(level.OwnerDeclaration);

        /// <summary>Whether the clause writes <paramref name="structure"/>, a structure <see cref="StructureOf"/> returned.</summary>
        public bool Writes(Algorithm structure) => _bodies.Contains(OpenProviderIdentity.DeclarationOf(structure));

        /// <summary>The level of <paramref name="reference"/>'s own body, declared at <paramref name="declaring"/>.</summary>
        public ElaboratedPropertyScope BodyOf(Algorithm.Alias reference, ElaboratedPropertyScope declaring)
        {
            var own = ElaboratedScopeLookup.CreateScope(reference, declaring);
            return Declares(declaring) ? Enter(own) : own;
        }

        /// <summary>
        /// The declaration <paramref name="name"/> of <paramref name="structure"/>, a body the clause writes, classified, when
        /// the written text fixes it; null when a module of the clause may change it (see the class remarks).
        /// </summary>
        public Property? Fixed(Algorithm structure, string name)
        {
            if (!_analyzed)
            {
                _analyzed = true;
                _reads = Analyze();
            }

            return _reads?.Fixed(structure, name);
        }

        // Null only for a reason in the text itself. A limit the measure or the analysis exceeds is never one: it propagates
        // to the operation (FrontEndPipeline.FinalizeElaboration, DeferredModuleRegion.CompileLoadedBody).
        private ClauseReads? Analyze()
        {
            if (pattern is null || branchLevel.Root.OwnerAlgorithm is not { } prelude) return null;
            var limits = StaticStructureAdmission.Measure(
                placeholder, prelude, region.Loader.ProcessingLimits, cancellationToken: judge.CancellationToken).Limits;
            var ledger = judge._bodyVisits?.ClauseAnalysisLedger?.Invoke(limits) ?? new StaticQueryResourceBudget(limits);
            var reads = new ClauseReads(this, branchLevel, ledger, region) { CancellationToken = judge.CancellationToken };
            reads.Collect(placeholder, pattern);
            return reads;
        }

        /// <summary>
        /// The structure of <paramref name="value"/>, declared at <paramref name="declaring"/>, as the written text gives it:
        /// the program's own answer for a declaration written outside the clause (<see cref="Outside"/>), and for one the
        /// clause writes the body itself, read through transparent references whose paths the owner walk alone follows
        /// (<see cref="TargetOf"/>). Null when it is not known before the clause is selected: a load value, a name only an
        /// <c>open</c> could supply, a run-time target. SHARED-DAG RULE: nor is any structure the clause writes when several
        /// of its places share one body. What the body declares then has no one site, and its places may be as many as the
        /// paths to it, which the walks of <see cref="Analyze"/> would follow one by one; a parsed clause writes each body once.
        /// </summary>
        public (Algorithm Structure, ElaboratedScopeLookup.StaticStructureScope Scope)? StructureOf(Algorithm value,
            ElaboratedPropertyScope declaring, bool provider = false)
        {
            var local = Declares(declaring) || Writes(value);
            // A load value the clause writes is a module it has not loaded; one written outside it, the program has.
            if ((local ? IsLoadValue(value) : ModuleLoader.IsModuleHolderDefinition(value))
                || local && (_sharesBodies ??= SharedBodyCensus.Of(placeholder, judge.CancellationToken) is not null)) return null;
            // A completed reference can hide a lookup through an open, even when the clause writes only its name.
            if (value is Algorithm.Alias { IsReference: true } reference) return TargetOf(reference, declaring, provider);
            if (!local) return Outside(judge.ProgramStructure(value, declaring));
            // A lone name or path the provisional body could not resolve: a module may supply what it denotes.
            if (!ReferenceEquals(ElaboratedScopeLookup.StaticReceiverStructure(value), value)) return null;
            Write(value);
            return (value, new ElaboratedScopeLookup.StaticStructureScope(declaring));
        }

        /// <summary>
        /// <paramref name="known"/>, the structure of a declaration written outside the clause. A module the program loaded,
        /// and every body declared in one, is there before the clause is selected: its text is already available (owner
        /// decision of 2026-12-12, option (b), item 8). Only a load directive the program has not resolved is not.
        /// </summary>
        public (Algorithm Structure, ElaboratedScopeLookup.StaticStructureScope Scope)? Outside(
            (Algorithm Structure, ElaboratedScopeLookup.StaticStructureScope Scope)? known)
            => known is not { } at || ModuleLoader.IsModuleHolderDefinition(at.Structure) ? null : known;

        /// <summary>The structure of a reference's target, following only owned names in its declaring scope.</summary>
        private (Algorithm Structure, ElaboratedScopeLookup.StaticStructureScope Scope)? TargetOf(Algorithm.Alias reference,
            ElaboratedPropertyScope declaring, bool provider)
        {
            FrontEndStack.Ensure();
            var references = provider ? _providers : _references;
            if (references.TryGetValue(reference, out var target)) return target;
            // Entered before it is followed: a path that comes back to the reference finds no structure.
            references.Add(reference, null);
            var own = BodyOf(reference, declaring);
            return references[reference] = Follow(reference.Target.UnwrapGraceOperand(), own, own, provider);
        }

        /// <summary>
        /// The written body whose members <paramref name="target"/>, an <c>open</c> target written at <paramref name="level"/>,
        /// provides; null when its path leads to none, and may lead to a module.
        /// </summary>
        public Algorithm? OpenedBody(Expr target, ElaboratedPropertyScope level)
            => Follow(target, level, ElaboratedScopeLookup.OpenBlockHeadLevel(level), provider: true)?.Structure;

        // Where a path the clause writes leads, its head found by the owner walk alone (a block's, declared at blockLevel).
        private (Algorithm Structure, ElaboratedScopeLookup.StaticStructureScope Scope)? Follow(Expr path,
            ElaboratedPropertyScope from, ElaboratedPropertyScope blockLevel, bool provider)
        {
            Algorithm value;
            ElaboratedPropertyScope at;
            switch (path.OpenTargetHead(out var steps))
            {
                case Expr.Resolve(var name) when ElaboratedScopeLookup.SelectOwnedDeclaration(from, name,
                        ElaboratedScopeLookup.OwnParameterBindings.Instance).TryGetProperty(out var found, out var hit):
                    (value, at) = (hit.Property.Value, found);
                    break;
                case Expr.AlgorithmExpr(var block):
                    if (Declares(from)) Write(block);
                    (value, at) = (block, blockLevel);
                    break;
                default:
                    return null;
            }

            foreach (var step in steps)
            {
                if (StructureOf(value, at, provider) is not { } known
                    || ElaboratedScopeLookup.TryLookupProperty(known.Structure, step) is not { } member) return null;
                if (!provider && Writes(known.Structure) && Fixed(known.Structure, step) is null) return null;
                (value, at) = (member.Property.Value, ElaboratedScopeLookup.BodyLevelOf(known.Structure, known.Scope.Level));
            }

            return StructureOf(value, at, provider);
        }

        /// <summary>One part of the clause's text: whether a module may change what it requires, and the parts that read it.</summary>
        private sealed class Part
        {
            public bool MayChange;
            public readonly List<Part> Readers = [];
        }

        /// <summary>
        /// What one written piece of the clause is made of, a declaration, a level's <c>open</c> list, a block written in a row
        /// or the clause's own rows: the part its value reads when it is evaluated, and its whole text, the declarations
        /// written inside it included, which is all a path through it can select.
        /// </summary>
        private class Piece
        {
            public readonly Part Value = new();
            public readonly Part Text = new();

            public Piece() => Value.Readers.Add(Text);
        }

        /// <summary>One declaration of the clause, with its classified view.</summary>
        private sealed class Declaration : Piece
        {
            public Property? Classified;
        }

        /// <summary>The <c>open</c> list of one level: its targets, the names they provide, and whether one may be a module's.</summary>
        private sealed class OpenList
        {
            public readonly Piece Targets = new();
            public readonly HashSet<string> Names = new(StringComparer.Ordinal);
            public bool MayOpenModule;
        }

        /// <summary>
        /// WHAT A MODULE MAY CHANGE in the classified text of the clause, a closure over the names written in it. The
        /// classification rule finds everything a declaration requires from names: those its value writes; those of the
        /// declarations they denote; and those of <c>open</c> targets, the list of every body its value writes
        /// (<c>PropertyDependencyGraph.CollectOpenTargetSeeds</c>, whether or not a lookup consults it) and the lists a lookup
        /// consults on its way, whichever target provides the name. So a declaration may change only when one of these does, or
        /// when one of them is itself a name a module may change:
        /// <list type="bullet">
        /// <item>a name no level declares, when the lookup meets an <c>open</c> that may be a module's before, or at, the
        /// nearest level that provides it (RES-02);</item>
        /// <item>a parameter a body inferred, when a module may be opened inside that body or around it: the body then need
        /// not infer the name;</item>
        /// <item>a load value.</item>
        /// </list>
        /// THE LIST A BODY INFERS is decided by its own text, so what reads the list reads that text. Every name inside the
        /// body that no written declaration binds reads it: the body may bind the name, or come to.
        /// A name read as a value reads what its declaration's value reads. A path, or an <c>open</c> target, may select any
        /// member the name leads to, so it reads the whole text of the declaration that name denotes and, through it, of every
        /// declaration named there. That can only make a check wait, never judge one too early. What is declared outside the
        /// clause is the program's, classified before any module of the clause.
        /// </summary>
        private sealed class ClauseReads(ClauseText clause, ElaboratedPropertyScope branchLevel, StaticQueryResourceBudget ledger,
            DeferredModuleRegion region) : AstWalker
        {
            private readonly Dictionary<object, Dictionary<string, Declaration>> _declarations = new(ReferenceEqualityComparer.Instance);
            private readonly Dictionary<ElaboratedPropertyScope, OpenList> _opens = new(ReferenceEqualityComparer.Instance);
            // The levels in or below which the clause writes an open that may be a module's.
            private readonly HashSet<ElaboratedPropertyScope> _modulesInside = new(ReferenceEqualityComparer.Instance);
            // What decides the parameter list of each body that writes none: the value of the piece the body is.
            private readonly Dictionary<ElaboratedPropertyScope, Part> _lists = new(ReferenceEqualityComparer.Instance);
            private readonly Stack<Part> _changed = new();
            // The lookup cache of this private view, so that no level of it reaches the cache of the chain it hangs under.
            private readonly OpenMemberIndexCache _indexes = new();
            private ElaboratedPropertyScope _scope = branchLevel;
            private Pattern? _pattern;
            // The piece the walk is in: the clause's own rows, until it enters a declaration, an open list or a block.
            private Piece _reader = new();
            private bool _insideOpenBlock;
            // What was read for the current reader at the current level: a shared node, or a name written again, adds nothing there.
            private Visits _visited = new();

            private sealed class Visits
            {
                public readonly HashSet<object> Nodes = new(ReferenceEqualityComparer.Instance);
                // Each name with how it was read: as a parameter, or through to all the declaration it names may hold.
                public readonly HashSet<(string Name, bool Parameter, bool Through)> Names = [];
            }

            protected override bool VisitsExplicitParameterDeclarations => false;

            // SHARED-DAG RULE (AstWalker audit): this walker reads nothing from a clause head, so the per-path head walk is skipped.
            public override void VisitPattern(Pattern pattern) { }

            public Property? Fixed(Algorithm structure, string name)
                => _declarations.TryGetValue(OpenProviderIdentity.DeclarationOf(structure), out var declared)
                    && declared.TryGetValue(name, out var declaration) && !declaration.Value.MayChange
                        ? declaration.Classified
                        : null;

            public void Collect(Algorithm body, Pattern pattern)
            {
                if (region.Exposure is not { } exposure
                    || PropertyExposureResolver.ClassifyProvisionalBranch(body, exposure, pattern, ledger, CancellationToken) is not { } classified)
                    return;
                _pattern = pattern;
                base.VisitAlgorithm(classified);
                foreach (var (level, text) in _lists)
                {
                    if (MayLoseParameter(level)) Change(text);
                }

                while (_changed.TryPop(out var changed))
                {
                    foreach (var reader in changed.Readers) Change(reader);
                }
            }

            private void Change(Part part)
            {
                if (part.MayChange) return;
                part.MayChange = true;
                _changed.Push(part);
            }

            private Declaration DeclarationOf(object body, string name)
            {
                if (!_declarations.TryGetValue(body, out var declared))
                    _declarations.Add(body, declared = new(StringComparer.Ordinal));
                if (!declared.TryGetValue(name, out var declaration))
                    declared.Add(name, declaration = new());
                return declaration;
            }

            // The current piece reads the other's value, or may select anything written in it.
            private void Read(Piece piece, bool through)
            {
                (through ? piece.Text : piece.Value).Readers.Add(_reader.Value);
                piece.Text.Readers.Add(_reader.Text);
            }

            private void ReadName(string name, bool through = false)
            {
                if (!_visited.Names.Add((name, Parameter: false, through))) return;
                // With a refused signature group the placeholder is detected only. A reference may still acquire
                // implicit arguments, whereas written parameter reads already have their final owner.
                if (region.Structure?.UnresolvedProvisionalBodies is not null) Change(_reader.Value);
                var owned = ElaboratedScopeLookup.SelectOwnedDeclaration(_scope, name, ElaboratedScopeLookup.OwnParameterBindings.Instance);
                if (owned.TryGetProperty(out var declaring, out _))
                {
                    if (clause.Declares(declaring)) Read(DeclarationOf(declaring.OwnerDeclaration, name), through);
                }
                else if (owned.TryGetParameter(out var binding)) ReadParameterOf(binding);
                else
                {
                    ReadLists(_scope);
                    ReadOpened(name);
                }
            }

            // A lookup resolves every target of each level it consults, so it reads them all, up to the level that decides it.
            private void ReadOpened(string name)
            {
                for (var level = _scope; level is not null && clause.Declares(level); level = level.Parent)
                {
                    ledger.Work(1, CancellationToken);
                    if (!_opens.TryGetValue(level, out var opens)) continue;
                    if (opens.MayOpenModule)
                    {
                        Change(_reader.Value);
                        return;
                    }

                    ledger.Reserve(1, CancellationToken);
                    Read(opens.Targets, through: true);
                    if (opens.Names.Contains(name)) return;
                }
            }

            // A parameter reference is written, or passes a binding on. One no level binds by name resolution is a parameter
            // forwarding itself added, for a callee that needs it (Q-04): it stays while the callee stays and nothing around
            // comes to bind the name.
            private void ReadParameter(string name)
            {
                if (!_visited.Names.Add((name, Parameter: true, Through: false))) return;
                for (var level = _scope; level is not null && clause.Declares(level); level = level.Parent)
                {
                    if (!level.BindsParameter(name)) continue;
                    ReadParameterOf(level);
                    return;
                }

                ReadLists(_scope);
            }

            private void ReadParameterOf(ElaboratedPropertyScope binding)
            {
                if (_lists.ContainsKey(binding)) ReadLists(binding);
            }

            // A name no written declaration binds is looked up past every body that could infer it. Here and in ReadOpened one
            // name adds edges at every level around it, so the text alone does not bound them: each such step is a slot too.
            private void ReadLists(ElaboratedPropertyScope from)
            {
                for (var level = from; level is not null && clause.Declares(level); level = level.Parent)
                {
                    ledger.Work(1, CancellationToken);
                    if (!_lists.TryGetValue(level, out var text)) continue;
                    ledger.Reserve(1, CancellationToken);
                    text.Readers.Add(_reader.Value);
                }
            }

            // A clause body infers none: a name nothing binds is undeclared there.
            private static bool Infers(ElaboratedPropertyScope level)
                => level is { BranchPattern: null, OwnerAlgorithm: Algorithm.Alias or Algorithm.User { HasExplicitParameterList: false } };

            // A parameter forwarding added is its callee's: it goes only when the callee's own text changes.
            private bool MayLoseParameter(ElaboratedPropertyScope level)
            {
                if (level.OwnerAlgorithm is not Algorithm.User body || body.NameResolutionParameterPatterns.Count == 0) return false;
                if (_modulesInside.Contains(level)) return true;
                for (var around = level.Parent; around is not null && clause.Declares(around); around = around.Parent)
                {
                    if (_opens.TryGetValue(around, out var opens) && opens.MayOpenModule) return true;
                }

                return false;
            }

            private void ModuleInside(ElaboratedPropertyScope level)
            {
                for (var at = level; at is not null && clause.Declares(at) && _modulesInside.Add(at); at = at.Parent) { }
            }

            public override void VisitAlgorithm(Algorithm algorithm)
            {
                FrontEndStack.Ensure();
                ledger.Work(1, CancellationToken);
                if (IsLoadValue(algorithm)) Change(_reader.Value);
                else base.VisitAlgorithm(algorithm);
            }

            private void Enter(Algorithm body)
            {
                var pattern = _pattern;
                _pattern = null;
                _scope = clause.Enter(ElaboratedScopeLookup.CreateScope(body, _scope, memberIndexes: _indexes,
                    completedContext: CompletedStructureContext.For(body, _scope, pattern), branchPattern: pattern));
                _visited = new();
                if (Infers(_scope)) _lists.Add(_scope, _reader.Value);
            }

            protected override void VisitUserAlgorithm(Algorithm.User algorithm)
            {
                var (scope, visited) = (_scope, _visited);
                Enter(algorithm);
                try { base.VisitUserAlgorithm(algorithm); }
                finally { (_scope, _visited) = (scope, visited); }
            }

            protected override void VisitAliasAlgorithm(Algorithm.Alias algorithm)
            {
                var (scope, visited) = (_scope, _visited);
                Enter(algorithm);
                try { base.VisitAliasAlgorithm(algorithm); }
                finally { (_scope, _visited) = (scope, visited); }
            }

            protected override void VisitConditionalAlgorithm(Algorithm.Conditional algorithm)
            {
                var (scope, visited) = (_scope, _visited);
                _pattern = null;
                if (algorithm.Opens.Count > 0) Enter(algorithm);
                try
                {
                    foreach (var open in algorithm.Opens) VisitOpenExpression(open);
                    foreach (var branch in algorithm.Branches)
                    {
                        _pattern = branch.Pattern;
                        VisitAlgorithm(branch.Body);
                    }
                }
                finally { (_scope, _visited, _pattern) = (scope, visited, null); }
            }

            protected override void VisitProperty(Property property)
            {
                var (reader, visited) = (_reader, _visited);
                var declaration = DeclarationOf(_scope.OwnerDeclaration, property.Name);
                declaration.Classified = property;
                declaration.Text.Readers.Add(reader.Text);
                _reader = declaration;
                try
                {
                    // A hoisted right-hand side is rows of its written owner (as NeverPassingReadValidator.VisitProperty), which
                    // infers its parameters from them too.
                    if (property.Value is Algorithm.User { IsAssignmentDeconstructionSource: true } source)
                    {
                        declaration.Value.Readers.Add(reader.Value);
                        _visited = new();
                        foreach (var row in source.Output) VisitExpr(row);
                    }
                    else VisitAlgorithm(property.Value);
                }
                finally { (_reader, _visited) = (reader, visited); }
            }

            // What a target leads through is read by the body that writes it, and by each lookup that consults its level
            // (ReadOpened). Its head is found by the owner walk alone; an inline block is a region at the prelude.
            protected override void VisitOpenExpression(Expr expression)
            {
                if (!_opens.TryGetValue(_scope, out var opens))
                {
                    _opens.Add(_scope, opens = new());
                    Read(opens.Targets, through: true);
                }

                if (clause.OpenedBody(expression, _scope) is { } body)
                {
                    ledger.Work(body.Properties.Count, CancellationToken);
                    foreach (var property in body.Properties)
                    {
                        if (property.IsPublic) opens.Names.Add(property.Name);
                    }
                }
                else
                {
                    opens.MayOpenModule = true;
                    ModuleInside(_scope);
                }

                var (scope, reader, insideOpenBlock) = (_scope, _reader, _insideOpenBlock);
                _reader = opens.Targets;
                try
                {
                    switch (expression.OpenTargetHead())
                    {
                        case Expr.Resolve(var name) when ElaboratedScopeLookup.SelectOwnedDeclaration(_scope, name,
                                ElaboratedScopeLookup.OwnParameterBindings.Instance).TryGetProperty(out var declaring, out _):
                            if (clause.Declares(declaring)) Read(DeclarationOf(declaring.OwnerDeclaration, name), through: true);
                            break;
                        case Expr.AlgorithmExpr(var block):
                            _scope = ElaboratedScopeLookup.OpenBlockHeadLevel(_scope);
                            if (!_insideOpenBlock)
                            {
                                block = PropertyExposureResolver.ClassifyProvisionalOpenBlock(block, _scope.OwnerAlgorithm!,
                                    region.Loader.ProcessingLimits, ledger, CancellationToken);
                                _insideOpenBlock = true;
                            }
                            VisitBlock(block);
                            break;
                    }
                }
                finally { (_scope, _reader, _insideOpenBlock) = (scope, reader, insideOpenBlock); }
            }

            private protected override void VisitCallArguments(OutputBundle arguments)
            {
                if (_visited.Nodes.Add(arguments)) base.VisitCallArguments(arguments);
            }

            public override void VisitExpr(Expr expr)
            {
                FrontEndStack.Ensure();
                ledger.Work(1, CancellationToken);
                if (!_visited.Nodes.Add(expr)) return;
                switch (expr)
                {
                    case Expr.Resolve resolve:
                        ReadName(resolve.Name);
                        return;
                    case Expr.Param parameter:
                        ReadParameter(parameter.Name);
                        return;
                    case Expr.DotCall dot:
                        VisitDotCall(dot);
                        return;
                    case Expr.AlgorithmExpr(var block):
                        VisitBlock(block);
                        return;
                    // A directive written in a row is a module's value.
                    case Expr.Call when expr.TryGetUnresolvedLoadArguments(out _):
                        Change(_reader.Value);
                        return;
                    default:
                        base.VisitExpr(expr);
                        return;
                }
            }

            // A path of the row that writes a block may select anything the block declares.
            private void VisitBlock(Algorithm block)
            {
                var (reader, written) = (_reader, new Piece());
                Read(written, through: true);
                _reader = written;
                try { VisitAlgorithm(block); }
                finally { _reader = reader; }
            }

            // An edge whose receiver is written as a name may select what the name leads to; the fallback is read where the
            // edge may miss.
            private void VisitDotCall(Expr.DotCall dot)
            {
                if (dot.Target.UnwrapGraceOperand() is Expr.Resolve(var name)) ReadName(name, through: true);
                else VisitExpr(dot.Target);
                if (dot.LexicalFallbackMayBeSelected()) VisitExpr(dot.EffectiveLexicalFallback);
                if (dot.Args is { } args) VisitCallArguments(args);
            }
        }
    }
}
