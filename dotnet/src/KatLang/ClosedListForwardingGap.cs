namespace KatLang;

/// <summary>
/// Diagnostic-only: why ONE written bare reference received no arguments. Formula lifting is by binding NAME, and a
/// closed parameter list (a written list or a clause branch pattern) never gains a parameter (PAR-04), so implicit-argument
/// resolution leaves a VALUE-role reference to a callable that requires supplied arguments unlifted when the enclosing
/// closed list cannot supply every name the callee's lifting signature needs; the reference stays its run-time
/// zero-argument demand (Q-15). The resolver records that decision ON THE OCCURRENCE
/// (<see cref="Expr.Resolve.ForwardingGap"/>): the written name and the callee capture names no existing parameter
/// binding supplies, exactly as its closed-list verdict computed them (<c>ImplicitArgumentResolver.MissingClosedListForwardingNames</c>:
/// the callee's declaration order, first occurrence each, an enclosing parameter binding counted as supplied, Q-04).
///
/// <para>When THAT read's own zero-argument demand is rejected, the evaluator copies the note onto the rejection's
/// <see cref="EvalError.ArityMismatch"/> (<see cref="EvalError.ArityMismatch.ForwardingGap"/>), and
/// <see cref="KatLangError"/> explains the zero arguments before any other guidance. A shared callee read from another
/// scope gets that scope's own verdict. An explicit call, an inline alias block and a lone forwarding row carry no note. The note never takes part in
/// resolution, lifting or evaluation, and no record's equality, hash or text sees it.</para>
/// </summary>
internal sealed class ClosedListForwardingGap(string readName, IReadOnlyList<string> missingNames)
{
    /// <summary>The written name of the reference that received no arguments.</summary>
    internal string ReadName { get; } = readName;

    /// <summary>
    /// The callee capture names nothing in scope supplies, in the callee's declaration order, first occurrence each; never
    /// empty. The resolver's one verdict list for the callee in the reference's region, never written after it is built.
    /// </summary>
    internal IReadOnlyList<string> MissingNames { get; } = missingNames;
}
