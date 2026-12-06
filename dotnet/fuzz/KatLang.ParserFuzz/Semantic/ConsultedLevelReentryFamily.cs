using System.Collections.Immutable;
using System.Globalization;
using System.Text;

namespace KatLang.ParserFuzz;

/// <summary>
/// THE CONSULTED-LEVEL RE-ENTRY FAMILY (<c>docs/design/language-rules/evaluator-and-hosting.md</c>, THE CONSULTED LEVEL IS
/// A LANDING): a small deterministic family of ordinary programs in which a reader inside a namespace selects one of
/// the namespace's members through the namespace's name, and a later reader selects the same member from outside.
/// The frontend fuzz seed <c>px_consulted_level_reentry</c> is one case of it, verbatim.
///
/// <para><b>The level.</b> Every case declares <c>L(z)</c>, which opens <c>T.U</c>; <c>U</c>, declared in <c>L</c>'s
/// own member <c>T</c>, reads its <see cref="Binding"/> by bare name, and <c>D</c> reads <c>U</c>'s <c>C</c>
/// through the open. The inside reader <c>B</c> selects <c>D</c> through <c>L</c>'s name (<c>L.D</c>), through a
/// transparent alias <c>A = L</c> (<c>A.D</c>) declared in <c>L</c> or beside it, or through the enclosing <c>M</c>'s
/// name (<c>M.L.D</c>) (<see cref="Route"/>), written as <c>B</c>'s value, in a block held by a call argument or a list
/// item, or in <c>L</c>'s own member <c>N(w)</c> (<see cref="InsideReader"/>). <c>L</c>'s output is <c>B</c>, <c>N(2)</c>
/// for the nested reader, or <c>B + Missing</c> during recovery. The outside reader <c>X</c> follows <c>L</c>: in an
/// output row's block, as a member of a sibling <c>P(p)</c>, or one level further down in <c>P</c>'s <c>R(r)</c>
/// (<see cref="OutsideReader"/>), selecting
/// <c>D</c> through <c>L</c>'s name, the alias declared beside <c>L</c> or <c>M.L.D</c> (<see cref="OutsideRoute"/>).</para>
///
/// <para><b>The binding.</b> In a RE-ENTRY case <c>U</c> reads <c>L</c>'s own parameter <c>z</c>, alone at the
/// program's root or in an enclosing <c>M(m)</c>, or beside <c>m</c> (<c>z + m</c>). In the base, without the consulted level's
/// landing the reader inside <c>L</c> settles <c>D</c>'s walk under a key above <c>L</c> that the share keeps for every
/// site with a matching absence record, and the outside reader, checked from <c>L</c>'s parent, takes it and publishes
/// <c>z@-1</c>: an owner on no level of its chain. The series' overflowed inside record already restricts reuse to
/// its own site. In each CONTROL <c>U</c> reads <c>m</c> and omits <c>z</c>. Both sides of the bound-owner and
/// mixed-footprint pairs also read every enclosing <c>vk</c>. Both readers reach every binding the control reads.</para>
///
/// <para><b>The base.</b> Its 27 re-entry cases take every (route, inside reader, outside reader) of the first three
/// routes and inside readers once. Their binding is <c>(r + i + o) mod 3</c> over (<see cref="Binding.RootLevel"/>,
/// <see cref="Binding.WrappedLevel"/>, <see cref="Binding.WrappedBoth"/>) and their outside route is the alias where
/// <c>(r + 2i + o) mod 3 = 1</c>, with <c>r</c>, <c>i</c> and <c>o</c> the enum positions: each binding meets each level
/// of the three other factors three times and the alias three times. Each control repeats its re-entry case's shape
/// and outside route with <see cref="Binding.WrappedOuter"/>. The seed is the re-entry case whose factors are all at
/// position 0.</para>
///
/// <para><b>The extensions</b> (2026-12-03) follow the base, whose cases keep their order, ids and sources, and each
/// has a control per re-entry case. QUALIFIED RE-ENTRY: 9 re-entry cases whose inside reader spells <c>D</c> as
/// <c>M.L.D</c>, every (inside holder, outside reader) of the base once, with <see cref="Binding.WrappedLevel"/> where
/// <c>i + o</c> is even and <see cref="Binding.WrappedBoth"/> otherwise, and the outside route <c>(i + 2o) mod 3</c> over
/// (<see cref="OutsideRoute.Name"/>, <see cref="OutsideRoute.Alias"/>, <see cref="OutsideRoute.Qualified"/>). THE
/// ABSENCE SERIES: the landing tests' hand-written deeper program (<c>ExposureConsultedLevelLandingTests</c>, "deeper
/// levels"), verbatim at no absent owner, and with <c>D</c> also passing the members <c>V</c> of
/// <see cref="ConsultedLevelReentryCase.AbsentOwners"/> root-level owners <c>Qk(ak)</c> to <c>Apply</c>: no level of
/// either reader's chain holds a <c>Qk</c>, so the inside settlement's absence record lists each of them. At
/// <c>SettlementShare.MaxFootprint</c> owners the record is full, one more makes it unavailable. A RECOVERY TREE: the
/// sibling-member reader's shape with four front-end diagnostics (<see cref="ConsultedLevelReentryCase.Recovering"/>).</para>
///
/// <para><b>The shared-settlement series</b> (2026-12-04) follows the recovery tree: the absence series' program with
/// <c>MaxFootprint - 1</c>, <c>MaxFootprint</c> and <c>MaxFootprint + 1</c> absent owners and <c>M</c>'s own reader
/// <c>public Z = M.L.D + m</c> after <c>P</c> (<see cref="ConsultedLevelReentryCase.ReaderInM"/>). <c>M</c>'s level is
/// settled before <c>L</c>'s and <c>P</c>'s, so <c>Z</c>'s settlement of <c>D</c>'s walk, computed from <c>M</c>, is
/// the first one the share can keep. The outside reader <c>X</c> asks for the same key from the same site and takes it,
/// absorbing its absence record into its own. The inside reader meets it from <c>L</c>. In the re-entry case the record
/// lists <c>L</c>, whose <c>z</c> is on no level of <c>M</c>'s chain. It is complete at <c>MaxFootprint - 1</c> owners and
/// unavailable from <c>MaxFootprint</c>. The control's record lists the owners alone and is unavailable only at
/// <c>MaxFootprint + 1</c>.</para>
///
/// <para><b>The bound-owner series</b> (2026-12-04) separates the bound-owner footprint from the absence record.
/// It is the qualified member reader's program with the deeper outside reader (<c>public B = M.L.D</c> as <c>L</c>'s
/// output, <c>P.R.X = M.L.D + r</c>) inside <see cref="ConsultedLevelReentryCase.BoundOwners"/> enclosing owners
/// <c>Wk(vk)</c>, each of whose output is its call of the next, and <c>U</c> also reads every <c>vk</c>. <c>B</c>'s
/// reference leaves <c>L</c>, <c>M</c> and every <c>Wk</c> through those outputs, so each level above settles it with
/// the owners below as its BOUND owners, and <c>D</c>'s walk reads the membership of each one whose parameter
/// <c>U</c> reads: present, so no entry of an absence record. At the program's root that is every <c>Wk</c>,
/// <c>M</c> and, in a re-entry case, <c>L</c>. The series takes <c>MaxFootprint - 3</c> to <c>MaxFootprint</c>
/// enclosing owners, so the re-entry case's footprint passes <c>MaxFootprint</c> from the third count and the
/// control's at the fourth, while no absence record of either holds more than <c>L</c>.</para>
///
/// <para><b>The mixed-footprint series</b> (2026-12-06, last) passes the footprint's limit with memberships of both
/// kinds (<see cref="ConsultedLevelReentryCase.InMixedFootprintSeries"/>). It is the bound-owner series' program inside
/// <c>MaxFootprint / 2</c> enclosing owners, with <c>D</c> also reading the members <c>V</c> of
/// <c>MaxFootprint / 2 - 2</c> to <c>MaxFootprint / 2</c> root-level owners <c>Qk(ak)</c> in a branch no run takes
/// (<c>public D = C + if(false, Q1.V + …, 0)</c>). At the program's root <c>D</c>'s walk reads the present membership
/// of every <c>Wk</c>, <c>M</c> and, in a re-entry case, <c>L</c>, and the missing membership of every <c>Qk</c>, which
/// is on no level of either reader's chain and so also an entry of the absence record. Together that is
/// <c>MaxFootprint</c> to <c>MaxFootprint + 2</c> memberships in the re-entry case and one fewer in the control, while
/// each kind alone stays below the limit and no absence record holds more than the <c>Qk</c> and <c>L</c>.</para>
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

        /// <summary><c>M.L.D</c>, through the enclosing <c>M</c>'s name (a wrapped binding only).</summary>
        Qualified,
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

        /// <summary>
        /// <c>N(w) = { public B = M.L.D + w ⏎ w }</c>, with <c>L</c>'s output row <c>N(2)</c>: <c>B</c> in <c>L</c>'s own
        /// member, one level below <c>L</c> (the absence and shared-settlement series).
        /// </summary>
        Nested,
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

        /// <summary><c>M.L.D</c>, through the enclosing <c>M</c>'s name (a wrapped binding only).</summary>
        Qualified,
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

        /// <summary>The control reads <c>M</c>'s <c>m</c> and omits <c>L</c>'s <c>z</c>.</summary>
        WrappedOuter,
    }

    /// <summary>
    /// The base's 27 re-entry cases in (route, inside reader, outside reader) order and their 27 controls, then the
    /// qualified re-entry cases, the absence series, the recovery tree, the shared-settlement series, the bound-owner
    /// series and the mixed-footprint series, each group's re-entry cases before its controls.
    /// </summary>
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
/// <param name="AbsentOwners">
/// How many root-level owners <c>Qk(ak) = { public V = ak ⏎ V }</c> precede the program, with <c>D</c> reading
/// <c>C + Apply([Q1.V, …])</c>, or <c>C + if(false, Q1.V + …, 0)</c> in the mixed-footprint series. The absence,
/// shared-settlement and mixed-footprint series vary this count. Other groups have none.
/// </param>
/// <param name="Recovering">
/// A RECOVERY TREE: <c>L</c> also opens the undeclared <c>Nowhere</c> and the algorithm <c>Apply</c>, which has a
/// parameter and so is no provider; <c>L</c>'s output row adds the undeclared <c>Missing</c>; and the sibling reader
/// <c>P(p)</c> has no output. The front end reports each and still publishes the elaborated tree's metadata.
/// </param>
/// <param name="ReaderInM">
/// The shared-settlement series: <c>M</c> also declares its own reader <c>public Z = M.L.D + m</c> after <c>P</c>, whose
/// settlement of <c>D</c>'s walk from <c>M</c> is computed before either other reader's.
/// </param>
/// <param name="BoundOwners">
/// The bound-owner and mixed-footprint series: how many owners <c>Wk(vk) = { … ⏎ Wk+1(k + 1) }</c> enclose <c>M</c>,
/// the innermost one's output being <c>M(1)</c>, with <c>U</c> also reading every <c>vk</c>. Other groups have none.
/// </param>
internal sealed partial record ConsultedLevelReentryCase(
    ConsultedLevelReentryFamily.Binding Binding,
    ConsultedLevelReentryFamily.Route Route,
    ConsultedLevelReentryFamily.InsideReader Inside,
    ConsultedLevelReentryFamily.OutsideReader Outside,
    ConsultedLevelReentryFamily.OutsideRoute OutsideRoute,
    int AbsentOwners = 0,
    bool Recovering = false,
    bool ReaderInM = false,
    int BoundOwners = 0)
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

    /// <summary>
    /// Whether the case has the absence series' program: the hand-written deeper program, grown by absent owners. The
    /// shared-settlement series (<see cref="ReaderInM"/>) has it too.
    /// </summary>
    public bool InAbsenceSeries => Inside == ConsultedLevelReentryFamily.InsideReader.Nested;

    /// <summary>
    /// Whether the case is in the mixed-footprint series: the bound-owner series' program whose <c>D</c> also reads
    /// absent owners, in a branch no run takes.
    /// </summary>
    public bool InMixedFootprintSeries => BoundOwners > 0 && AbsentOwners > 0;

    /// <summary>
    /// Whether the program declares <c>Apply(f) = 0</c> first: every case but the hand-written program itself (the
    /// absence series at no absent owner) and the bound-owner and mixed-footprint series, which read no <c>Apply</c>.
    /// </summary>
    public bool DeclaresApply => (!InAbsenceSeries || AbsentOwners > 0) && BoundOwners == 0;

    /// <summary>
    /// The stable case id: <c>clr/{binding}/{route}-{inside reader}/{outside reader}-{outside route}</c>, then
    /// <c>/absent-{n}</c> for absent owners, <c>/recovery</c> for a recovery tree, <c>/reader-in-m</c> for the
    /// shared-settlement series and <c>/bound-{n}</c> for enclosing owners (the bound-owner series; the mixed-footprint
    /// series has both <c>/absent-{n}</c> and <c>/bound-{n}</c>).
    /// </summary>
    public string Id => $"clr/{Kebab(Binding)}/{Kebab(Route)}-{Kebab(Inside)}/{Kebab(Outside)}-{Kebab(OutsideRoute)}"
        + (AbsentOwners > 0 ? string.Create(CultureInfo.InvariantCulture, $"/absent-{AbsentOwners}") : "")
        + (Recovering ? "/recovery" : "")
        + (ReaderInM ? "/reader-in-m" : "")
        + (BoundOwners > 0 ? string.Create(CultureInfo.InvariantCulture, $"/bound-{BoundOwners}") : "");

    /// <summary>The source program (LF line ends, two-space indentation, a final LF).</summary>
    public string Source
    {
        get
        {
            var inside = Route switch
            {
                ConsultedLevelReentryFamily.Route.Name => "L.D",
                ConsultedLevelReentryFamily.Route.Qualified => "M.L.D",
                _ => "A.D",
            };
            var outside = OutsideRoute switch
            {
                ConsultedLevelReentryFamily.OutsideRoute.Name => "L.D",
                ConsultedLevelReentryFamily.OutsideRoute.Qualified => "M.L.D",
                _ => "A.D",
            };
            var binder = Binding switch
            {
                ConsultedLevelReentryFamily.Binding.WrappedOuter => "m",
                ConsultedLevelReentryFamily.Binding.WrappedBoth => "z + m",
                _ => "z",
            };
            var absentReads = Enumerable.Range(1, AbsentOwners).Select(static k => string.Create(CultureInfo.InvariantCulture, $"Q{k}.V")).ToList();
            binder += string.Concat(Enumerable.Range(1, BoundOwners).Select(static k => string.Create(CultureInfo.InvariantCulture, $" + v{k}")));

            var level = new List<string>
            {
                Recovering ? "open T.U, Nowhere, Apply" : "open T.U",
                "T = { public U = { public C = 1",
                $"  {binder} }} }}",
                AbsentOwners == 0 ? "public D = C + 0"
                    : InMixedFootprintSeries ? $"public D = C + if(false, {string.Join(" + ", absentReads)}, 0)"
                    : $"public D = C + Apply([{string.Join(", ", absentReads)}])",
            };
            if (Route == ConsultedLevelReentryFamily.Route.AliasInside)
                level.Add("A = L");
            level.AddRange(Inside switch
            {
                ConsultedLevelReentryFamily.InsideReader.Member => [$"public B = {inside}"],
                ConsultedLevelReentryFamily.InsideReader.Argument => [$"public B = Apply({{ public K = {inside}", "  K })"],
                ConsultedLevelReentryFamily.InsideReader.List => [$"public B = [{{ public K = {inside}", "  K }][0]"],
                _ => ["N(w) = {", $"  public B = {inside} + w", "  w", "}"],
            });
            level.Add(InAbsenceSeries ? "N(2)" : Recovering ? "B + Missing" : "B");

            var body = new List<string> { "L(z) = {" };
            body.AddRange(level.Select(static line => "  " + line));
            body.Add("}");
            if (DeclaresOutsideAlias)
                body.Add("A = L");
            body.AddRange(Outside switch
            {
                ConsultedLevelReentryFamily.OutsideReader.Row => [$"{{ public X = Apply({outside})", "  X }.X"],
                ConsultedLevelReentryFamily.OutsideReader.Member when Recovering => ["P(p) = {", $"  public X = {outside}", "}", "L(1)"],
                ConsultedLevelReentryFamily.OutsideReader.Member => ["P(p) = {", $"  public X = {outside}", "  p", "}", "L(1)"],
                _ => ["P(p) = {", "  R(r) = {", $"    public X = {outside} + r", "    r", "  }", "  R(p)", "}"],
            });
            if (ReaderInM)
                body.Add("public Z = M.L.D + m");
            if (Outside == ConsultedLevelReentryFamily.OutsideReader.Deeper)
                body.Add("L(1) + P(3)");

            var text = new StringBuilder();
            if (DeclaresApply)
                text.Append("Apply(f) = 0\n");
            for (var k = 1; k <= AbsentOwners; k++)
                text.Append(CultureInfo.InvariantCulture, $"Q{k}(a{k}) = {{ public V = a{k}\n  V }}\n");
            // The bound-owner series' enclosing owners, outermost first: each one's output is its call of the next.
            var indent = "";
            for (var k = 1; k <= BoundOwners; k++)
            {
                text.Append(indent).Append(CultureInfo.InvariantCulture, $"W{k}(v{k}) = {{\n");
                indent += "  ";
            }

            if (Wrapped)
            {
                text.Append(indent).Append("M(m) = {\n");
                foreach (var line in body)
                    text.Append(indent).Append("  ").Append(line).Append('\n');
                text.Append(indent).Append("}\n").Append(indent).Append(InAbsenceSeries ? "M(4)\n" : "M(1)\n");
            }
            else
            {
                foreach (var line in body)
                    text.Append(line).Append('\n');
            }

            for (var k = BoundOwners; k >= 1; k--)
            {
                indent = indent[2..];
                text.Append(indent).Append("}\n").Append(indent).Append(CultureInfo.InvariantCulture, $"W{k}({k})\n");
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
