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
/// selection, an operator), makes the answer unknown. A list position is read on demand, so <c>[1 / 0]</c> still
/// supplies one item. The exceptions are the forms elaboration can turn into a spread: a call to a declaration written
/// with the output-spreading marker, and a bare reference that formula lifting makes such a call
/// (<c>ImplicitArgumentResolver.SpreadIfMarked</c>). Both are unknown wherever they stand as a whole position.</para>
/// <para><b>Cost.</b> One visit per node, and none inside a block that declares anything, so no node is read for two
/// assignments. The recursion follows written delimiters only, whose nesting the parser has just admitted and parsed
/// with larger frames at this very stack position; operator, postfix and spread chains are not descended.</para>
/// </summary>
internal static class WrittenItemCount
{
    /// <summary>The item count of captured <paramref name="rows"/> after the parser has ruled out recovery, or null when uncertain.</summary>
    public static int? OfCapturedRows(IReadOnlyList<Expr> rows) => Captured(rows)?.Count;

    /// <summary>
    /// The one-level view of a value that is certain to be produced: its item count, the view of its only item (read
    /// only when there is exactly one, and null when that item's value is not certain), and whether a spread, which
    /// reads every item, is certain to succeed.
    /// </summary>
    private sealed class ItemView(int count, ItemView? onlyItem, bool spreads)
    {
        /// <summary>A number, a string or a Boolean: one item, itself.</summary>
        public static readonly ItemView Scalar = new(1, onlyItem: null, spreads: true);

        /// <summary>The empty sequence.</summary>
        public static readonly ItemView Empty = new(0, onlyItem: null, spreads: true);

        public int Count => count;

        public ItemView? OnlyItem => ReferenceEquals(this, Scalar) ? this : onlyItem;

        public bool Spreads => spreads;
    }

    /// <summary>The view of a written expression's value. Every variant is classified: a new one has to say whether its value is certain.</summary>
    private static ItemView? ViewOf(Expr value) => value switch
    {
        Expr.Num or Expr.StringLiteral or Expr.BoolLiteral => ItemView.Scalar,
        Expr.Unary(UnaryOp.Minus, Expr.Num) => ItemView.Scalar,
        Expr.EmptySequence => ItemView.Empty,
        Expr.Capture(var slots) => Captured(slots),
        Expr.ListLiteral(var items) => Listed(items),
        // A block of rows alone has the capture of its rows as its value; one without rows has no output.
        Expr.AlgorithmExpr(Algorithm.User { Properties.Count: 0, Opens.Count: 0, ParameterPatterns.Count: 0, Output.Count: > 0 } block)
            => Captured(block.Output),
        Expr.AlgorithmExpr or Expr.Unary or Expr.Binary or Expr.Comparison or Expr.Index
            or Expr.Resolve or Expr.Param or Expr.Grace or Expr.Call or Expr.DotCall or Expr.NativeCall
            or Expr.SequenceSpread or Expr.SequenceConstruct => null,
    };

    /// <summary>
    /// Ordinary capture: every row's value is read, a written spread contributes its operand's items, nothing is
    /// <c>()</c>, one item is that item, and several are one sequence.
    /// </summary>
    private static ItemView? Captured(IReadOnlyList<Expr> rows)
    {
        var count = 0;
        ItemView? last = null;
        foreach (var row in rows)
        {
            if (row is Expr.SequenceSpread(var operand))
            {
                if (ViewOf(operand) is not { Spreads: true } opened)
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

        return count switch
        {
            0 => ItemView.Empty,
            1 => last,
            _ => new ItemView(count, onlyItem: null, spreads: true),
        };
    }

    /// <summary>A list keeps its boundary at every length, and an ordinary position is one item whatever reading it would do.</summary>
    private static ItemView? Listed(IReadOnlyList<Expr> items)
    {
        var count = 0;
        var spreads = true;
        ItemView? last = null;
        foreach (var item in items)
        {
            if (item is Expr.SequenceSpread(var operand))
            {
                if (ViewOf(operand) is not { Spreads: true } opened)
                    return null;
                count += opened.Count;
                last = opened.Count == 0 ? last : opened.OnlyItem;
            }
            else
            {
                if (!StaysOneItem(item))
                    return null;
                count++;
                last = ViewOf(item);
                spreads &= last is not null;
            }
        }

        return new ItemView(count, count == 1 ? last : null, spreads);
    }

    /// <summary>
    /// Whether a list position written without a spread is one item after elaboration too. Declaration-level output
    /// spreading inserts a spread only around a whole call, a written one or the one formula lifting makes of a bare
    /// name or member path; every other form stands for one value.
    /// </summary>
    private static bool StaysOneItem(Expr item) => item switch
    {
        Expr.Num or Expr.StringLiteral or Expr.BoolLiteral or Expr.EmptySequence or Expr.Capture or Expr.ListLiteral
            or Expr.AlgorithmExpr or Expr.Unary or Expr.Binary or Expr.Comparison or Expr.Index => true,
        Expr.Resolve or Expr.Param or Expr.Grace or Expr.Call or Expr.DotCall or Expr.NativeCall
            or Expr.SequenceSpread or Expr.SequenceConstruct => false,
    };
}
