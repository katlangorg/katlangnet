using KatLang.Evaluation;

namespace KatLang.TestInfrastructure;

/// <summary>
/// The arguments a test hands a builtin entry directly (<c>Evaluator.ApplyBuiltinCountedResolved</c> and its twin,
/// a sequence-pipeline service): supplied cells, the one argument form the evaluator has
/// (<see cref="Evaluator.ResolvedArgumentAlgorithm"/>). Each is built by the helper the evaluator's own constructions
/// use: <see cref="Evaluator.SupplyCell"/> for a written argument, with its written slot recorded as the supply
/// formation records it, and <see cref="NeedCell.Ready"/> for produced data.
/// </summary>
internal static class SuppliedArguments
{
    /// <summary>
    /// The written block <paramref name="block"/> supplied in <paramref name="ctx"/>: a VALUE slot demands the block's
    /// value, and an invoking slot projects the block (an inline alias through its target) in that context.
    /// </summary>
    public static Evaluator.ResolvedArgumentAlgorithm Block(Algorithm block, Evaluator.EvalCtx ctx)
    {
        var written = new Expr.AlgorithmExpr(block);
        return new(Evaluator.SupplyCell(written, ctx, [])) { Source = written };
    }

    /// <summary>Produced data: the completed value <paramref name="value"/>, with no written slot.</summary>
    public static Evaluator.ResolvedArgumentAlgorithm Value(Result value)
        => new(NeedCell.Ready(new(value, value.ValueCount())));
}
