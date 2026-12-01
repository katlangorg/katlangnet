namespace KatLang;

/// <summary>
/// Passive, parse-scoped record of the parser's CLAUSE GROUPING: for every same-name clause group, in the order
/// the parser elaborates the groups, the ordered pre-grouping clauses it hands to
/// <see cref="Algorithm.ElaborateClauseGroup"/> and the algorithm that call returns. One instance belongs to ONE
/// observed parse (<see cref="Parser.ParseSyntaxObservingClauseGroups"/>); it is never static and never ambient,
/// so a record can never leak across parses, runs or threads, and a fresh instance holds no group.
///
/// <para>The observed and unobserved parses share one implementation, so the AST, the diagnostics and the spans
/// are identical: the parser only hands this record what it already passed to and received from the grouping
/// operation. The result is recorded BEFORE the parser applies a family's output-spreading marker, which is not
/// part of grouping.</para>
///
/// <para>Internal and excluded from every public API. The front-end decision differential compares each record
/// with Lean's <c>Algorithm.elaborateClauseGroup</c> on the same clauses (Q-35; formal correspondence ledger,
/// row FD-11); the record has no semantic meaning of its own.</para>
/// </summary>
internal sealed class ClauseGroupObservations
{
    private readonly List<ObservedClauseGroup> _groups = [];

    /// <summary>Every group the observed parse elaborated, in the order the parser elaborated them.</summary>
    public IReadOnlyList<ObservedClauseGroup> Groups => SafeReadOnlyCollection.OverList(_groups);

    internal void Record(string name, IReadOnlyList<CondBranch> clauses, Algorithm grouped)
        => _groups.Add(new ObservedClauseGroup(name, SafeReadOnlyCollection.Over(clauses.ToArray()), grouped));
}

/// <summary>
/// One same-name clause group as the parser grouped it: the group's name, its clauses in written order as the
/// parser handed them to <see cref="Algorithm.ElaborateClauseGroup"/> (each head pattern with its parsed body),
/// and the algorithm that call returned.
/// </summary>
internal sealed record ObservedClauseGroup(string Name, IReadOnlyList<CondBranch> Clauses, Algorithm Grouped);
