namespace KatLang;

/// <summary>
/// THE FIXED VERDICT (MOD-10; owner decisions of 2026-12-11, question 2 (c), and of 2026-12-12, option (b)): the one
/// question every pass asks on the provisional text of a clause that loads a module, before it withholds a diagnostic of
/// that text — whether the verdict reads only written text no module of the clause can change. A fixed verdict is reported
/// before the clause is selected, as the very diagnostic the pass gives the same text when the clause is selected (the same
/// code, message, fields and position), and in the order the passes give it for the same clause without its load. Every
/// other verdict waits for the clause's selection (<see cref="DeferredModuleRegion"/>). Nothing is acquired, fetched or
/// elaborated for the question: it reads the provisional text the pass is walking anyway, elaborated as if the clause's
/// modules were empty.
/// <para>WHY THE ANSWER CANNOT CHANGE. A module enters a clause only through a <c>load</c> directive, as an <c>open</c>
/// target or as a load value. An <c>open</c> supplies a name only where no level declares it (RES-02), inference makes a
/// parameter only of a name nothing binds (PAR-03), automatic forwarding passes on the bindings written names already have,
/// never an opened name (Q-04), and no source, a module included, can declare <c>load</c> (Q-62). So a verdict is fixed when
/// everything it reads is one of these:</para>
/// <list type="bullet">
/// <item>a name the owner walk finds, which consults no <c>open</c>, or the reserved <c>load</c>, which nothing declares;</item>
/// <item>a free name beside value loads only, or an ambiguity when no level up to and including the deciding one
/// holds an <c>open</c> that may be a module's (<see cref="ConsultsModule"/>);</item>
/// <item>a declaration written outside the clause, which the program elaborated before any module of the clause is known
/// (a module the program itself has loaded counts only for a never-passing path), or what the clause's written text alone
/// gives one of the clause's declarations — a binder, a written parameter list, the members a body declares and their
/// visibility (<see cref="Fixes(BindingSource)"/>);</item>
/// <item>the structure of a receiver or <c>open</c> target reached by such a name and such steps (<see cref="FixedPath"/>).</item>
/// </list>
/// What a body of the clause infers is not among them: a module may supply a name the body reads, or decide whether an edge
/// of the body selects a member or falls back to a name. A verdict that reads it waits, like one that reads a load value
/// of the clause, a name only an <c>open</c> could supply, or a structure behind a reference whose target the written text
/// does not show. The test is made on names: a verdict can wait although no module could in fact change it, never be given
/// too early. The never-passing judgment asks the same question of the classified text, where it can also prove a
/// declaration of the clause fixed (<see cref="NeverPassingReadValidator"/>, <c>ClauseText</c>).
/// <para>One instance serves one pass's walk of one clause, the outermost loading clause it meets: a clause nested in the
/// text is part of it, loading or not, and becomes a region of its own only when the body around it materializes.</para>
/// </summary>
internal sealed class FixedVerdicts
{
    /// <summary>Facts of the original text, before directive bodies can be replaced by modules.</summary>
    internal readonly record struct Clause(bool ValueLoadsOnly);

    // Check once at detection. An inline open block starts a separate lexical chain, but its loads still belong
    // to the same compilation unit. The census includes algorithms below a shared expression in a host tree.
    internal static Clause? Inspect(Algorithm body, CancellationToken cancellationToken)
    {
        var valueLoadsOnly = true;
        var shared = SharedBodyCensus.Of(body, observations: null, InspectOpens, cancellationToken);
        return shared is null ? new Clause(valueLoadsOnly) : null;

        void InspectOpens(Algorithm algorithm)
        {
            if (!valueLoadsOnly) return;
            foreach (var target in algorithm.Opens)
                if (target.OpenTargetHead().TryGetUnresolvedLoadArguments(out _)) valueLoadsOnly = false;
        }
    }

    private readonly Clause _clause;

    // The level of the family the clause belongs to, and every level around it: what is declared there is the program's. A
    // level is known by its key in the admitting operation when it has one (Identity), so a level the owner walk returns from
    // the operation's lookup facts is the same level as the one the pass built.
    private readonly HashSet<object> _around = [];

    /// <param name="diagnostics">The pass's own bag, which a fixed verdict is reported into at the place the walk gives it.</param>
    /// <param name="family">The level the clause's family is declared at: its branch bodies are the levels below it.</param>
    /// <param name="clause">The facts recorded when detection first reached this text.</param>
    internal FixedVerdicts(DiagnosticBag diagnostics, ElaboratedPropertyScope family, Clause clause)
    {
        _clause = clause;
        Diagnostics = diagnostics;
        for (var level = family; level is not null; level = level.Parent) _around.Add(Identity(level));
    }

    /// <summary>The bag a fixed verdict is reported into.</summary>
    internal DiagnosticBag Diagnostics { get; }

    /// <summary>What a name lookup of a verdict reads.</summary>
    internal enum NameRead
    {
        /// <summary>The reserved <c>load</c>: no source declares it, so no <c>open</c> can supply it (Q-62).</summary>
        Reserved,

        /// <summary>A binding on a written parameter list or in a branch pattern.</summary>
        Binding,

        /// <summary>A declaration written in the program around the clause, found without an open.</summary>
        Declaration,

        /// <summary>A name no level declares and no <c>open</c> supplies: every level's opens are read.</summary>
        Unbound,

        /// <summary>A name the opens of one level decide: the opens of every level up to that one are read.</summary>
        Opened,
    }

    // Whether the owner walk found a written declaration at the head of an open target or bare callee.
    // The reporting pass already selected the remaining steps using the declaring scope's own facts.
    internal bool FixesDeclaration(ElaboratedPropertyScope site, Expr path, bool readsBindings = false)
        => path.UnwrapGraceOperand().OpenTargetHead() is Expr.Resolve(var name)
            && Fixes(site, name, NameRead.Declaration, path: path, readsBindings: readsBindings);

    // A written parameter or clause binder has a declaration even in the absence of all the unit's modules.
    // The collision walk carries this fact with the nearest parameter's span. Detection has the owning level.
    internal enum BindingSource { Inferred, ParameterList, BranchPattern }

    internal static bool Fixes(BindingSource source) => source is BindingSource.ParameterList or BindingSource.BranchPattern;

    /// <summary>
    /// A verdict is fixed only if every lookup, declaration and optional receiver it reads is fixed by the
    /// written text. A diagnostic involving forwarding also reads the parameter bindings up to the family.
    /// </summary>
    internal bool Fixes(ElaboratedPropertyScope site, string name, NameRead read,
        ElaboratedPropertyScope? deciding = null, Expr? path = null, OwnedDeclaration? owned = null,
        bool readsBindings = false)
    {
        switch (read)
        {
            case NameRead.Binding:
                if (owned is not { } found || !found.TryGetParameter(out var binding)
                    || !Fixes(ParametersOf(binding))) return false;
                break;
            case NameRead.Declaration:
                var declaration = ElaboratedScopeLookup.SelectOwnedDeclaration(site, name,
                    ElaboratedScopeLookup.OwnParameterBindings.Instance);
                if (!declaration.TryGetProperty(out var declaring, out _) || declaring.Parent is null
                    || InClause(declaring)) return false;
                break;
            case NameRead.Unbound:
                if (!_clause.ValueLoadsOnly || ConsultsModule(site, upTo: null)) return false;
                break;
            case NameRead.Opened when deciding is not null:
                if (ConsultsModule(site, deciding)) return false;
                break;
            case NameRead.Reserved:
                break;
            default:
                return false;
        }

        if (path is not null && !FixedPath(path, site, openTarget: read == NameRead.Declaration)) return false;

        if (readsBindings)
        {
            for (var level = site; InClause(level); level = level.Parent!)
            {
                if (!Fixes(ParametersOf(level))) return false;
            }
        }

        return true;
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
            if (level.OwnerAlgorithm is { } owner)
            {
                foreach (var target in owner.Opens)
                {
                    if (!FixedPath(target, level, openTarget: true)) return true;
                }
            }

            if (ReferenceEquals(level, upTo)) return false;
        }

        return false;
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
    {
        Algorithm value;
        ElaboratedPropertyScope at;
        switch (openTarget ? path.OpenTargetHead(out var steps) : path.UnwrapGraceOperand().OpenTargetHead(out steps))
        {
            case Expr.AlgorithmExpr(var block):
                (value, at) = (block, openTarget ? ElaboratedScopeLookup.OpenBlockHeadLevel(level) : level);
                // An inline open block is a region of the clause at the prelude.
                if (openTarget && !InClause(at)) return steps.Count == 0;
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

        return WrittenProvider(ref value, ref at);
    }

    // A transparent reference may hide an opened name. A simple chain of outside references has written
    // evidence only when every link is owned. Do not follow a reference to an open, load or provisional body.
    private bool WrittenProvider(ref Algorithm value, ref ElaboratedPropertyScope at)
    {
        HashSet<Algorithm>? seen = null;
        while (!value.IsModuleRoot && !IsLoadValue(value))
        {
            if (ReferenceEquals(ElaboratedScopeLookup.StaticReceiverStructure(value), value)) return true;
            if (InClause(at) || !(seen ??= new(ReferenceEqualityComparer.Instance)).Add(value)) return false;
            var target = value is Algorithm.Alias alias ? alias.Target : value.Output[0];
            if (target.UnwrapGraceOperand() is not Expr.Resolve(var name)
                || !ElaboratedScopeLookup.SelectOwnedDeclaration(at, name, ElaboratedScopeLookup.OwnParameterBindings.Instance)
                    .TryGetProperty(out var declaring, out var hit)) return false;
            (value, at) = (hit.Property.Value, declaring);
        }

        return false;
    }

    // A level's key in the admitting operation, or the level itself.
    private static object Identity(ElaboratedPropertyScope level) => (object?)level.StaticContext?.Key ?? level;

    // A load directive written as a body's one row: a module the clause loads as a value.
    private static bool IsLoadValue(Algorithm value) => ModuleLoader.IsModuleHolderDefinition(value);

    // A level binds what its clause pattern binds (a level the operation built knows the pattern by its key), or what its
    // written parameter list declares.
    private static BindingSource ParametersOf(ElaboratedPropertyScope binding)
        => binding.BranchPattern is not null || binding.StaticContext?.Key.BindingRegion is not null
            ? BindingSource.BranchPattern : ParametersOf(binding.OwnerAlgorithm);

    internal static BindingSource ParametersOf(Algorithm? owner)
        => owner is { HasExplicitParameterList: true } ? BindingSource.ParameterList : BindingSource.Inferred;
}
