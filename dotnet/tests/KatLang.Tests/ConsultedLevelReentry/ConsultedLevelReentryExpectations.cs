namespace KatLang.ParserFuzz;

internal sealed partial record ConsultedLevelReentryCase
{
    /// <summary>
    /// One declaration's constructed classification: its display path as Lean's <c>memberExposures</c> spells it
    /// (property names, <c>#</c> for an anonymous level), and every binding it requires by name and owner position,
    /// counted in scope levels from its declaring level; none for an exported declaration.
    /// </summary>
    internal sealed record ExpectedDeclaration(IReadOnlyList<string> Path, IReadOnlyList<(string Name, int Depth)> Requirements)
    {
        public string Name => Path[^1];
    }

    /// <summary>The Lean definition's name.</summary>
    public string LeanName => $"clr{Binding}{Route}{Inside}{Outside}{OutsideRoute}";

    /// <summary>
    /// THE CONSTRUCTED CLASSIFICATION of every declaration. <c>D</c> reads <c>C</c> through the open of <c>T.U</c>, whose
    /// <c>U</c> reads the binding, so <c>D</c> requires it: <c>z</c> at <c>L</c> (position 0 from <c>D</c>) and <c>m</c>
    /// at <c>M</c> (position 1). <c>U</c> requires the same one level further down, and so do the inside readers
    /// <c>B</c> (position 0) and <c>K</c>, two levels below <c>L</c> (its block and <c>B</c>). <c>L</c> requires what is
    /// bound above it, <c>m</c>, and an alias of <c>L</c> reads <c>L</c>. The outside reader keeps only requirements
    /// reachable from its own check site (owner decision Q1): never <c>L</c>'s <c>z</c>, <c>m</c> when <c>M</c> binds it,
    /// and <c>R</c>'s <c>r</c>. Every other declaration is exported.
    /// </summary>
    public IReadOnlyList<ExpectedDeclaration> ExpectedDeclarations
    {
        get
        {
            var declarations = new List<ExpectedDeclaration>();
            string[] owner = Wrapped ? ["#", "M"] : ["#"];
            var outer = ReadsOuterBinder;

            Add(["#", "Apply"]);
            if (Wrapped)
                Add(["#", "M"]);
            Add([.. owner, "L"], OuterOnly(0));
            Add([.. owner, "L", "T"]);
            Add([.. owner, "L", "T", "U"], Binders(1));
            Add([.. owner, "L", "T", "U", "C"]);
            Add([.. owner, "L", "D"], Binders(0));
            if (Route == ConsultedLevelReentryFamily.Route.AliasInside)
                Add([.. owner, "L", "A"], OuterOnly(1));
            Add([.. owner, "L", "B"], Binders(0));
            if (Inside != ConsultedLevelReentryFamily.InsideReader.Member)
                Add([.. owner, "L", "B", "#", "K"], Binders(2));
            if (DeclaresOutsideAlias)
                Add([.. owner, "A"], OuterOnly(0));
            switch (Outside)
            {
                case ConsultedLevelReentryFamily.OutsideReader.Row:
                    Add([.. owner, "#", "X"], OuterOnly(1));
                    break;
                case ConsultedLevelReentryFamily.OutsideReader.Member:
                    Add([.. owner, "P"]);
                    Add([.. owner, "P", "X"], OuterOnly(1));
                    break;
                default:
                    Add([.. owner, "P"]);
                    Add([.. owner, "P", "R"]);
                    Add([.. owner, "P", "R", "X"], [.. OuterOnly(2), ("r", 0)]);
                    break;
            }

            return declarations;

            // The binding at a declaration whose distance to L is `level`: z at L, m one level above it.
            (string, int)[] Binders(int level)
                => [.. outer ? [("m", level + 1)] : Array.Empty<(string, int)>(), .. ReadsLevelBinder ? [("z", level)] : Array.Empty<(string, int)>()];

            (string, int)[] OuterOnly(int depth) => outer ? [("m", depth)] : [];

            void Add(string[] path, params (string Name, int Depth)[] requirements)
                => declarations.Add(new(path, [.. requirements.OrderBy(static r => r.Name, StringComparer.Ordinal).ThenBy(static r => r.Depth)]));
        }
    }

    /// <summary>
    /// The constructed outcome of a run: <c>B</c> is <c>D</c>'s <c>1</c>, or <c>Apply</c>'s <c>0</c> when <c>K</c> is a call
    /// argument; the row reader passes <c>L.D</c> to <c>Apply</c>, which never demands it, so its row is <c>0</c>; the
    /// member reader's row is <c>L(1)</c>, which is <c>B</c>; the deeper reader's row adds <c>P(3)</c>, which is
    /// <c>R(3)</c>, <c>3</c>.
    /// </summary>
    public string ExpectedValue
    {
        get
        {
            var b = Inside == ConsultedLevelReentryFamily.InsideReader.Argument ? 0 : 1;
            return (Outside switch
            {
                ConsultedLevelReentryFamily.OutsideReader.Row => 0,
                ConsultedLevelReentryFamily.OutsideReader.Member => b,
                _ => b + 3,
            }).ToString(System.Globalization.CultureInfo.InvariantCulture);
        }
    }
}
