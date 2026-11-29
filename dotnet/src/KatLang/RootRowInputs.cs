namespace KatLang;

/// <summary>
/// ROOT ROW INPUTS (Q-42, owner decision of 2026-11-28): for each written OUTPUT ROW of a program
/// root, the INFERRED ROOT INPUTS that row requires, in the root's signature order. A front-end fact
/// about the elaborated program, like <see cref="Property.RequiredAncestorParameters"/> for a
/// declaration: the exposure pass settles it from the same summaries that classify a property
/// (<c>PropertyExposureResolver.RootRowInputsOf</c>), so a row requires a root input exactly when a
/// property declared at the root with that row as its body would be local-only on it. That covers the
/// input the row reads directly, the argument of a call formula lifting synthesized into the row, a
/// block written in the row that captures the input, and a declaration the row names whose value
/// captures it (transitively, through the settled binding identities). It is static: a row requires
/// its inputs whatever part of it a run would demand.
///
/// <para>The evaluator reads it in ONE place, the root-program contract
/// (<c>Evaluator.EvalWiredRootProgramCounted</c> and its async twin): a root whose parameter list
/// still requires a supplied argument runs its rows in written order and stops at the first row that
/// requires an input, reporting that row's inputs. Stored only when some row requires one; a root
/// that carries none — every host-built tree, and an elaborated root none of whose output rows
/// requires an input — keeps the whole-root report made before any row.</para>
///
/// <para>Lean: the <c>rootRows</c> argument of <c>runResultM</c> (<c>RootRowInputs</c>), an input
/// to the model like <c>PropDef.exposure</c>; the differential encoder emits it
/// (<c>LeanAstEncoder.EncodeRootRowInputs</c>). Carried by the root on the publication it already
/// holds (<see cref="CompletedStructurePublication.RootRowInputs"/>, read through
/// <see cref="Algorithm.User.RootRowInputs"/>), so no algorithm instance grows for it; immutable once
/// published.</para>
/// </summary>
internal sealed class RootRowInputs
{
    private readonly Algorithm.User _classifiedRoot;
    private readonly string[]?[] _rows;

    /// <param name="classifiedRoot">The published root whose rows, declarations and signature were classified.</param>
    /// <param name="rows">
    /// One entry per written output row: the distinct root inputs the row requires, in signature
    /// order, or null for a row that requires none. At least one entry is non-null.
    /// </param>
    internal RootRowInputs(Algorithm.User classifiedRoot, string[]?[] rows)
    {
        _classifiedRoot = classifiedRoot;
        _rows = rows;
        FirstRequiringRow = Array.FindIndex(rows, static names => names is { Length: > 0 });
        if (FirstRequiringRow < 0)
            throw new ArgumentException("Root row inputs are stored only when some row requires an input.", nameof(rows));
    }

    // Runtime wiring changes the parent. The facts describe the classified body and signature.
    internal bool AppliesTo(Algorithm.User root)
        => !root.HasExplicitParameterList
            && ReferenceEquals(root.Output, _classifiedRoot.Output)
            && ReferenceEquals(root.ParameterPatterns, _classifiedRoot.ParameterPatterns)
            && ReferenceEquals(root.Properties, _classifiedRoot.Properties)
            && ReferenceEquals(root.Opens, _classifiedRoot.Opens);

    /// <summary>The number of written output rows the facts describe.</summary>
    internal int RowCount => _rows.Length;

    /// <summary>The index of the first written output row that requires a root input.</summary>
    internal int FirstRequiringRow { get; }

    /// <summary>The root inputs output row <paramref name="row"/> requires, in signature order (empty for none).</summary>
    internal IReadOnlyList<string> NamesOf(int row)
        => (uint)row < (uint)_rows.Length && _rows[row] is { } names ? SafeReadOnlyCollection.Over(names) : [];
}
