namespace KatLang.Evaluation;

/// <summary>
/// INTERNAL TEST SEAM for the MUTATION GUARD of the exported calculation's entry (owner decision 2026-12-12,
/// option B with B1 (ii)): an exported calculation inherits nothing from its reader — no need cell, no value and
/// no binding context (<c>Evaluator.EnterExportedCalculation</c>; Lean <c>EvalCtx.enterExportedCalculation</c>). A run
/// whose budget is created while the seam is active restores ONE of the three inheritances to every exported
/// calculation (<see cref="Inheritance"/>), so the guard can show that each one changes a pinned outcome. Ambient per
/// asynchronous flow (like <see cref="TickCounterTestSeam"/>) and read ONCE, when a budget is created. No production
/// entry point activates it.
/// </summary>
internal sealed class ExportedCalculationTestSeam
{
    private static readonly AsyncLocal<ExportedCalculationTestSeam?> Ambient = new();

    /// <summary>The part of the reader's context a mutated exported calculation inherits.</summary>
    internal enum Inheritance
    {
        /// <summary>The reader's need cells, in a fresh binding context, with no values.</summary>
        NeedCells,

        /// <summary>The reader's values, in a fresh binding context, with no need cell.</summary>
        Values,

        /// <summary>The reader's binding-context identity, with no need cell and no value.</summary>
        BindingContext,
    }

    private ExportedCalculationTestSeam(Inheritance restores)
        => Restores = restores;

    /// <summary>The seam a budget created in the current flow captures, if any.</summary>
    internal static ExportedCalculationTestSeam? Current => Ambient.Value;

    /// <summary>The inheritance a run under this seam restores to every exported calculation.</summary>
    internal Inheritance Restores { get; }

    /// <summary>Makes every run created in this flow restore <paramref name="inheritance"/>, until disposed.</summary>
    internal static IDisposable Restore(Inheritance inheritance) => Install(new ExportedCalculationTestSeam(inheritance));

    private static IDisposable Install(ExportedCalculationTestSeam seam)
    {
        var previous = Ambient.Value;
        Ambient.Value = seam;
        return new Uninstall(previous);
    }

    private sealed class Uninstall(ExportedCalculationTestSeam? previous) : IDisposable
    {
        public void Dispose() => Ambient.Value = previous;
    }
}
