namespace KatLang;

/// <summary>A deferred occurrence keeps identities and completed program publications, never an eager query operation.</summary>
internal sealed record StaticStructureDeferredContext(
    ModuleUnitRegistry Registry,
    StaticScopeKey Declaring,
    Pattern Pattern,
    string BranchName,
    ParameterOwnership CapturedParameters)
{
    /// <summary>Facts about the written clause shared by the provisional passes. Null when this is not its first
    /// examination or a host has placed a body at several sites in it.</summary>
    internal FixedVerdicts.Clause? WrittenClause { get; init; }

    internal ImplicitArgumentResolver.ForwardableParameters? Forwardable { get; init; }

    /// <summary>
    /// Set, beside <see cref="Forwardable"/>, when implicit-argument resolution LEFT THE BRANCH'S PROVISIONAL BODY
    /// UNRESOLVED: its own signature selection was refused (<c>ImplicitArgumentResolver.ResolveProvisionalBranch</c>), so
    /// the body in the tree is the detected one and none of its forwardings was charged to the family. The value is the
    /// names of the bodies the selection was refused at (<c>SelectedSignatures.Refusals</c>), distinct, in
    /// first-occurrence order; never empty. Null for a provisional body that was resolved, and before resolution.
    /// <para>Read to WORD a refused materialization (<c>DeferredModuleRegion.ReportUnchargedEnclosingParameters</c>): a
    /// requirement such a branch's family never charged may be a forwarding to the program's own callable, so the report
    /// must not say a module provides the reference. The judgment before selection
    /// (<c>NeverPassingReadValidator.JudgeBeforeSelection</c>) treats a name that might gain implicit arguments as
    /// unresolved while still checking written captures. It decides no materialization's verdict. The list is compared
    /// by reference: nothing reads this record's equality.</para>
    /// </summary>
    internal IReadOnlyList<string>? UnresolvedProvisionalBodies { get; init; }

    /// <summary>
    /// Set, beside <see cref="Forwardable"/>, when implicit-argument resolution resolved the branch's provisional body but LEFT
    /// A REFERENCE OF IT AS WRITTEN, because what the reference denotes rests on an inference that A1 refuses there
    /// (<see cref="StaticStructureOperation.MetUndecidedFact"/>): the names of the bodies A1 refuses in the provisional body,
    /// distinct, in first-occurrence order; never empty. Null otherwise.
    /// <para>Read to WORD a refused materialization and for nothing else: nothing was charged for such a reference, and it may
    /// denote the program's own callable. The judgment before selection, which reads <see cref="UnresolvedProvisionalBodies"/>
    /// too, does not need this list: an inference a module can decide reads a name that module can supply, so whatever reads
    /// it waits for that name (<c>NeverPassingReadValidator.ClauseText</c>).</para>
    /// </summary>
    internal IReadOnlyList<string>? UndecidedProvisionalBodies { get; init; }
}
