using System.Collections.Immutable;
using System.Text;

namespace KatLang.ParserFuzz;

/// <summary>
/// THE CONSULTED-LEVEL RE-ENTRY FAMILY (<c>docs/design/language-rules/evaluator-and-hosting.md</c>, THE CONSULTED LEVEL IS
/// A LANDING): a small deterministic family of ordinary programs in which a reader inside a namespace selects one of
/// the namespace's members through the namespace's name, and a later reader selects the same member from outside.
/// The frontend fuzz seed <c>px_consulted_level_reentry</c> is one case of it, verbatim.
///
/// <para><b>The level.</b> Every case declares <c>L(z)</c>, which opens <c>T.U</c>; <c>U</c>, declared in <c>L</c>'s
/// own member <c>T</c>, reads its <see cref="Binding"/> by bare name, and <c>D = C + 0</c> reads <c>U</c>'s <c>C</c>
/// through the open. The inside reader <c>B</c> selects <c>D</c> through <c>L</c>'s name (<c>L.D</c>) or through a
/// transparent alias <c>A = L</c> (<c>A.D</c>) declared in <c>L</c> or beside it (<see cref="Route"/>), written as
/// <c>B</c>'s value or in a block held by a call argument or a list item (<see cref="InsideReader"/>). <c>L</c>'s output
/// is <c>B</c>. The outside reader <c>X</c> follows <c>L</c>: in an output row's block, as a member of a sibling
/// <c>P(p)</c>, or one level further down in <c>P</c>'s <c>R(r)</c> (<see cref="OutsideReader"/>), selecting <c>D</c>
/// through <c>L</c>'s name or the alias declared beside <c>L</c> (<see cref="OutsideRoute"/>).</para>
///
/// <para><b>The binding.</b> In a RE-ENTRY case <c>U</c> reads <c>L</c>'s own parameter <c>z</c>, alone at the
/// program's root or in an enclosing <c>M(m)</c>, or beside <c>m</c> (<c>z + m</c>). Without the consulted level's
/// landing the reader inside <c>L</c> settles <c>D</c>'s walk under a key above <c>L</c> that the share keeps for every
/// site, and the outside reader, checked from <c>L</c>'s parent, takes it and publishes <c>z@-1</c>: an owner on no level
/// of its chain. In the CONTROL of each shape the binding is owned at an outer level: <c>U</c> reads only <c>m</c>,
/// which both readers reach, so nothing depends on the landing.</para>
///
/// <para><b>Dimensions.</b> The 27 re-entry cases take every (route, inside reader, outside reader) once. Their binding
/// is <c>(r + i + o) mod 3</c> over (<see cref="Binding.RootLevel"/>, <see cref="Binding.WrappedLevel"/>,
/// <see cref="Binding.WrappedBoth"/>) and their outside route is the alias where <c>(r + 2i + o) mod 3 = 1</c>, with
/// <c>r</c>, <c>i</c> and <c>o</c> the enum positions: each binding meets each level of the three other factors three
/// times and the alias three times. Each control repeats its re-entry case's shape and outside route with
/// <see cref="Binding.WrappedOuter"/>. The seed is the re-entry case whose factors are all at position 0.</para>
/// </summary>
internal static class ConsultedLevelReentryFamily
{
    /// <summary>How the reader inside <c>L</c> spells <c>D</c>.</summary>
    internal enum Route
    {
        /// <summary><c>L.D</c>.</summary>
        Name,

        /// <summary><c>A.D</c>, with <c>A = L</c> declared inside <c>L</c>.</summary>
        AliasInside,

        /// <summary><c>A.D</c>, with <c>A = L</c> declared beside <c>L</c>.</summary>
        AliasOutside,
    }

    /// <summary>Where the reader inside <c>L</c> is written.</summary>
    internal enum InsideReader
    {
        /// <summary><c>public B = L.D</c>.</summary>
        Member,

        /// <summary><c>public B = Apply({ public K = L.D ⏎ K })</c>: <c>K</c> in a call argument's block.</summary>
        Argument,

        /// <summary><c>public B = [{ public K = L.D ⏎ K }][0]</c>: <c>K</c> in a list item's block.</summary>
        List,
    }

    /// <summary>Where the later reader outside <c>L</c> is written.</summary>
    internal enum OutsideReader
    {
        /// <summary><c>{ public X = Apply(L.D) ⏎ X }.X</c>, the program's (or <c>M</c>'s) output row.</summary>
        Row,

        /// <summary><c>P(p) = { public X = L.D ⏎ p }</c>, with the output row <c>L(1)</c>.</summary>
        Member,

        /// <summary><c>P(p) = { R(r) = { public X = L.D + r ⏎ r } ⏎ R(p) }</c>, with the output row <c>L(1) + P(3)</c>.</summary>
        Deeper,
    }

    /// <summary>How the reader outside <c>L</c> spells <c>D</c>.</summary>
    internal enum OutsideRoute
    {
        /// <summary><c>L.D</c>.</summary>
        Name,

        /// <summary><c>A.D</c>, with <c>A = L</c> declared beside <c>L</c>.</summary>
        Alias,
    }

    /// <summary>Which name <c>U</c> reads, and so which level binds what <c>D</c> requires.</summary>
    internal enum Binding
    {
        /// <summary><c>z</c>, bound by <c>L</c>; the program's root declares <c>L</c>.</summary>
        RootLevel,

        /// <summary><c>z</c>, bound by <c>L</c>, declared in <c>M(m)</c>.</summary>
        WrappedLevel,

        /// <summary><c>z + m</c>: <c>L</c>'s <c>z</c> and the enclosing <c>M</c>'s <c>m</c>.</summary>
        WrappedBoth,

        /// <summary>THE CONTROL: <c>m</c> alone, owned at <c>M</c>, a level both readers reach.</summary>
        WrappedOuter,
    }

    /// <summary>The 27 re-entry cases in (route, inside reader, outside reader) order, then their 27 controls.</summary>
    internal static IReadOnlyList<ConsultedLevelReentryCase> Cases { get; } = Build();

    private static IReadOnlyList<ConsultedLevelReentryCase> Build()
    {
        var cases = new List<ConsultedLevelReentryCase>();
        var prefix = ImmutableArray<int>.Empty;
        ChoiceTreeChooser chooser;
        do
        {
            chooser = new ChoiceTreeChooser(prefix);
            cases.Add(SemanticGrammar.BuildConsultedLevelReentry(chooser));
        }
        while (chooser.TryNext(out prefix));

        return cases.AsReadOnly();
    }
}

/// <summary>One generated case of <see cref="ConsultedLevelReentryFamily"/>.</summary>
internal sealed partial record ConsultedLevelReentryCase(
    ConsultedLevelReentryFamily.Binding Binding,
    ConsultedLevelReentryFamily.Route Route,
    ConsultedLevelReentryFamily.InsideReader Inside,
    ConsultedLevelReentryFamily.OutsideReader Outside,
    ConsultedLevelReentryFamily.OutsideRoute OutsideRoute)
{
    /// <summary>Whether this is the control of its shape: the binding is owned at an outer level.</summary>
    public bool IsControl => Binding == ConsultedLevelReentryFamily.Binding.WrappedOuter;

    /// <summary>Whether <c>M(m)</c> declares the shape (every binding but <see cref="ConsultedLevelReentryFamily.Binding.RootLevel"/>).</summary>
    public bool Wrapped => Binding != ConsultedLevelReentryFamily.Binding.RootLevel;

    /// <summary>Whether <c>U</c> reads <c>L</c>'s own <c>z</c>.</summary>
    public bool ReadsLevelBinder => Binding != ConsultedLevelReentryFamily.Binding.WrappedOuter;

    /// <summary>Whether <c>U</c> reads <c>M</c>'s <c>m</c>.</summary>
    public bool ReadsOuterBinder => Binding is ConsultedLevelReentryFamily.Binding.WrappedBoth or ConsultedLevelReentryFamily.Binding.WrappedOuter;

    /// <summary>Whether <c>A = L</c> is declared beside <c>L</c>.</summary>
    public bool DeclaresOutsideAlias
        => Route == ConsultedLevelReentryFamily.Route.AliasOutside || OutsideRoute == ConsultedLevelReentryFamily.OutsideRoute.Alias;

    /// <summary>The stable case id: <c>clr/{binding}/{route}-{inside reader}/{outside reader}-{outside route}</c>.</summary>
    public string Id => $"clr/{Kebab(Binding)}/{Kebab(Route)}-{Kebab(Inside)}/{Kebab(Outside)}-{Kebab(OutsideRoute)}";

    /// <summary>The source program (LF line ends, two-space indentation, a final LF).</summary>
    public string Source
    {
        get
        {
            var inside = Route == ConsultedLevelReentryFamily.Route.Name ? "L.D" : "A.D";
            var outside = OutsideRoute == ConsultedLevelReentryFamily.OutsideRoute.Name ? "L.D" : "A.D";
            var binder = Binding switch
            {
                ConsultedLevelReentryFamily.Binding.WrappedOuter => "m",
                ConsultedLevelReentryFamily.Binding.WrappedBoth => "z + m",
                _ => "z",
            };

            var level = new List<string> { "open T.U", "T = { public U = { public C = 1", $"  {binder} }} }}", "public D = C + 0" };
            if (Route == ConsultedLevelReentryFamily.Route.AliasInside)
                level.Add("A = L");
            level.AddRange(Inside switch
            {
                ConsultedLevelReentryFamily.InsideReader.Member => [$"public B = {inside}"],
                ConsultedLevelReentryFamily.InsideReader.Argument => [$"public B = Apply({{ public K = {inside}", "  K })"],
                _ => [$"public B = [{{ public K = {inside}", "  K }][0]"],
            });
            level.Add("B");

            var body = new List<string> { "L(z) = {" };
            body.AddRange(level.Select(static line => "  " + line));
            body.Add("}");
            if (DeclaresOutsideAlias)
                body.Add("A = L");
            body.AddRange(Outside switch
            {
                ConsultedLevelReentryFamily.OutsideReader.Row => [$"{{ public X = Apply({outside})", "  X }.X"],
                ConsultedLevelReentryFamily.OutsideReader.Member => ["P(p) = {", $"  public X = {outside}", "  p", "}", "L(1)"],
                _ => ["P(p) = {", "  R(r) = {", $"    public X = {outside} + r", "    r", "  }", "  R(p)", "}", "L(1) + P(3)"],
            });

            var text = new StringBuilder("Apply(f) = 0\n");
            if (Wrapped)
            {
                text.Append("M(m) = {\n");
                foreach (var line in body)
                    text.Append("  ").Append(line).Append('\n');
                text.Append("}\nM(1)\n");
            }
            else
            {
                foreach (var line in body)
                    text.Append(line).Append('\n');
            }

            return text.ToString();
        }
    }

    private static string Kebab<T>(T value) where T : struct, Enum
    {
        var name = value.ToString();
        var text = new StringBuilder();
        foreach (var ch in name)
        {
            if (char.IsUpper(ch) && text.Length > 0)
                text.Append('-');
            text.Append(char.ToLowerInvariant(ch));
        }

        return text.ToString();
    }
}
