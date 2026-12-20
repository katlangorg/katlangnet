namespace KatLang;

/// <summary>
/// HOW MANY ITEMS A WRITTEN RIGHT-HAND SIDE SURELY SUPPLIES to the unpacking receiver of an assignment
/// deconstruction (VAR-06, issue #157): the one static reading behind the advisory
/// <see cref="DiagnosticCode.DeconstructionCountMismatch"/>. It answers from the parser's tree alone and never
/// evaluates, resolves a name or loads anything; the runtime count check
/// (<c>Evaluator.BindNeedDeconstruction</c>) stays the one authority and is unchanged.
/// <para><b>The rule it reads</b> (VAR-05): ordinary capture combines the rows into one value, and the receiver opens
/// that value ONE level. So the answer is the number of items of the captured value's one-level view, and a capture of
/// one item is that item itself (VAL-03): <c>(1, 2)</c> supplies two items and so does <c>([(1, 2)]*)</c>, while
/// <c>[(1, 2)]</c> supplies one.</para>
/// <para><b>Known means certain.</b> A count is given only when every evaluation of the rows yields a value with that
/// many items. A row that can fail (<c>1 / 0</c>), or whose value only a run knows (a name, a call, a member path, a
/// selection, an operator), makes the answer unknown. This applies recursively inside a list. A failing
/// element prevents even a list of known width from reaching the assignment's count check.</para>
/// <para><b>Cost.</b> One visit per node, and none inside a block that declares anything, so no node is read for two
/// assignments. The recursion follows written delimiters only, whose nesting the parser has just admitted and parsed
/// with larger frames at this very stack position; operator, postfix and spread chains are not descended.</para>
/// </summary>
internal static class WrittenItemCount
{
    /// <summary>The item count of captured <paramref name="rows"/> after the parser has ruled out recovery, or null when uncertain.</summary>
    public static int? OfCapturedRows(IReadOnlyList<Expr> rows) => Captured(rows)?.Count;

    /// <summary>
    /// The one-level item count and the only item's view for a singleton. Every known
    /// value is complete, so its immediate items can also be opened.
    /// </summary>
    private sealed class ItemView(int count, ItemView? onlyItem)
    {
        /// <summary>A number, a string or a Boolean: one item, itself.</summary>
        public static readonly ItemView Scalar = new(1, onlyItem: null);

        /// <summary>The empty sequence.</summary>
        public static readonly ItemView Empty = new(0, onlyItem: null);

        public int Count => count;

        public ItemView? OnlyItem => ReferenceEquals(this, Scalar) ? this : onlyItem;
    }

    /// <summary>The view of a written expression's value. Every variant is classified: a new one has to say whether its value is certain.</summary>
    private static ItemView? ViewOf(Expr value) => value switch
    {
        Expr.Num or Expr.StringLiteral or Expr.BoolLiteral => ItemView.Scalar,
        Expr.Unary(UnaryOp.Minus, Expr.Num) => ItemView.Scalar,
        Expr.EmptySequence => ItemView.Empty,
        Expr.Capture(var slots) => Captured(slots),
        Expr.ListLiteral(var items) => Captured(items, list: true),
        // A block of rows alone has the capture of its rows as its value; one without rows has no output.
        Expr.AlgorithmExpr(Algorithm.User { Properties.Count: 0, Opens.Count: 0, ParameterPatterns.Count: 0, Output.Count: > 0 } block)
            => Captured(block.Output),
        Expr.AlgorithmExpr or Expr.Unary or Expr.Binary or Expr.Comparison or Expr.Index
            or Expr.Resolve or Expr.Param or Expr.Grace or Expr.Call or Expr.DotCall or Expr.NativeCall
            or Expr.SequenceSpread => null,
    };

    /// <summary>
    /// Every row must complete. Only a spread opens the row's value. A list always retains its
    /// boundary, while a capture of one item collapses to that item.
    /// </summary>
    private static ItemView? Captured(IReadOnlyList<Expr> rows, bool list = false)
    {
        var count = 0;
        ItemView? last = null;
        foreach (var row in rows)
        {
            if (row is Expr.SequenceSpread(var operand))
            {
                if (ViewOf(operand) is not { } opened)
                    return null;
                count += opened.Count;
                last = opened.Count == 0 ? last : opened.OnlyItem;
            }
            else
            {
                if (ViewOf(row) is not { } item)
                    return null;
                count++;
                last = item;
            }
        }

        if (list)
            return new ItemView(count, count == 1 ? last : null);

        return count switch
        {
            0 => ItemView.Empty,
            1 => last,
            _ => new ItemView(count, onlyItem: null),
        };
    }
}
