using KatLang.Tests.LanguageSpec;

namespace KatLang.Tests;

/// <summary>One CLAUSE-GROUPING WITNESS: a complete program whose same-name clause groups are compared.</summary>
internal sealed record ClauseGroupingWitness(string Id, string Shows, string Source);

/// <summary>
/// One clause group as it is compared: the parser's own grouping call, recorded where it happens
/// (<see cref="ClauseGroupObservations"/>: the ordered pre-grouping clauses the parser handed to
/// <see cref="Algorithm.ElaborateClauseGroup"/> and what that call returned), and the Lean text of both — the clauses as
/// the <c>List CondBranch</c> Lean's <c>Algorithm.elaborateClauseGroup</c> is applied to, and C#'s result as the
/// <c>Algorithm</c> Lean's must equal. <paramref name="Witness"/> names the program: a witness id, or
/// <c>spec/&lt;case id&gt;</c> for a group of the LanguageSpec corpus.
/// </summary>
internal sealed record ClauseGroupComparison(string Witness, ObservedClauseGroup Observed, string LeanClauses, string LeanGrouped)
{
    /// <summary>Whether C# grouped the clauses into a clause family rather than an ordinary algorithm.</summary>
    public bool IsFamily => Observed.Grouped is Algorithm.Conditional;

    /// <summary>
    /// Whether the group is a family whose FIRST clause writes an <c>open</c> while a sibling writes none: the inputs on
    /// which the historical X-10 shape (the family also owning its first branch's opens) differs from the rule, so the
    /// artifact also checks that the comparison exposes that shape from either side.
    /// </summary>
    public bool HasBranchOpenBesideOpenlessSibling
        => IsFamily
            && Observed.Clauses[0].Body.Opens.Count > 0
            && Observed.Clauses.Skip(1).Any(static clause => clause.Body.Opens.Count == 0);
}

/// <summary>
/// A clause group of a LanguageSpec program the parser accepts that the comparison leaves out, because it has no Lean
/// spelling: the program, the group's name and the reason (one of the reasons <see cref="ClauseGroupingDifferential"/>
/// enumerates).
/// </summary>
internal sealed record ClauseGroupExclusion(string Program, string Group, string Reason);

/// <summary>
/// The LanguageSpec side of the grouping comparison: how many programs the corpus holds, how many of them the parser
/// rejected (and how many groups it recorded in those, none compared), every compared group in corpus order and, within
/// a program, in the order the parser grouped them, and every group left out with its reason.
/// </summary>
internal sealed record CorpusClauseGrouping(
    int Programs,
    int RejectedPrograms,
    int RejectedProgramGroups,
    IReadOnlyList<ClauseGroupComparison> Comparisons,
    IReadOnlyList<ClauseGroupExclusion> Exclusions);

/// <summary>
/// THE DIRECT CHECK OF CLAUSE GROUPING (Q-35, decided 2026-11-30): Lean's <c>Algorithm.elaborateClauseGroup</c> is
/// normative for a complete ordered group of clauses representable in both models, so it is applied to the SAME ordered,
/// pre-grouping clause heads and bodies the C# parser grouped, and its result is compared with the result of the parser's
/// own call to <see cref="Algorithm.ElaborateClauseGroup"/>. Encoding C#'s finished family and evaluating it on both sides
/// would compare nothing about grouping: both evaluators would run C#'s decision.
///
/// <para><b>What is C#'s observation.</b> The parse records, at the parser's one grouping call, the group's clauses in
/// written order and the call's result (<see cref="Parser.ParseSyntaxObservingClauseGroups"/>), before the parser can copy
/// that algorithm to attach an output-spreading marker. Each clause's head
/// pattern and parsed body, and the result, are printed by <see cref="LeanAstEncoder"/>, which refuses what the Lean core
/// cannot spell instead of approximating it.</para>
///
/// <para><b>What the comparison observes.</b> The whole grouped algorithm as the encoder prints it (generated artifact
/// <c>lean/CoreTests/FrontEndDecisionCases.lean</c>, <c>groupsAs</c>): ordinary algorithm or clause family, the installed
/// parameter patterns (shape, kind, names, collecting binders), every open list — the family's own and each branch body's
/// — the bodies' properties and rows, and the branches in order with their heads. Outside it: what the encoder does not
/// print (source spans; C#'s written-list flag <c>Algorithm.User.HasExplicitParameterList</c>, which Lean's elaborated tree
/// has no counterpart for; a clause's recovered-head flag; parameter-declaration metadata), what the parser decides around
/// the call (which clauses form one group and their order, the family's visibility and output-spreading marker, its
/// diagnostics), and inputs with no Lean spelling: a META binder (Lean's <c>Pattern.bind</c> carries only its collecting
/// flag), a recovery placeholder, a literal the Lean core cannot spell, and a body that still holds a Grace marker (the
/// parser's bodies are raw syntax; parameter detection strips Grace later).</para>
///
/// <para><b>Where it is compared.</b> On the hand-selected WITNESSES (<see cref="Witnesses"/>), each group reviewed by
/// hand, and on every clause group of every LanguageSpec program the parser accepts (<see cref="Corpus"/>): the
/// canonical programs' heads, clause orders and open placements reach shapes the witnesses do not (literal heads of
/// every kind, a literal beside a binder, nested collectors and literals, empty structural items, families of three
/// clauses, an <c>open</c> in a later clause only). A corpus group with no Lean spelling is left out with an enumerated
/// reason, decided from its heads and raw bodies (<see cref="MetaBinder"/>, <see cref="UnspellableLiteral"/>,
/// <see cref="GraceMarker"/>); any other refusal fails the collection, so a group is never approximated and never
/// silently dropped. A program the parser rejects is not compared: its groups may hold recovered syntax.</para>
/// </summary>
internal static class ClauseGroupingDifferential
{
    /// <summary>A clause head binds a META name: Lean's <c>Pattern.bind</c> carries only its collecting flag.</summary>
    internal const string MetaBinder = "a clause head binds a META name";

    /// <summary>A clause head holds a literal the Lean core cannot spell (a fractional or quantum-bearing number, a control character).</summary>
    internal const string UnspellableLiteral = "a clause head holds a literal the Lean core cannot spell";

    /// <summary>A raw clause body still holds a Grace marker, which parameter detection strips later and the encoder refuses.</summary>
    internal const string GraceMarker = "a clause body still holds a Grace marker";

    /// <summary>The witnesses, in the order the artifact holds them. Each is a complete program that parses cleanly.</summary>
    public static IReadOnlyList<ClauseGroupingWitness> Witnesses { get; } =
    [
        new("owner-selection-witness",
            "a lone ordinary head whose body declares and reads a property: `Quote(rate)` installs its one parameter "
            + "pattern, and the body keeps its property and row (rows `5`, `100`)",
            "rate = 100\nQuote(rate) = {\n    Line = rate + 1\n    Line\n}\nQuote(4)\nrate"),

        new("branch-open-stays-in-its-branch",
            "the X-10 witness: only the first clause of `PriceFor` opens `Special`, so the family owns no open and the "
            + "sibling reads the enclosing `open Defaults` (rows `100`, `2`; a family that owned the copied open would give "
            + "`100` twice)",
            "open Defaults\nDefaults = { public Price = 2 }\nSpecial = { public Price = 100 }\n\nPriceFor(0) = {\n    open Special\n"
            + "    Price\n}\nPriceFor(item) = Price\n\nPriceFor(0)\nPriceFor(1)"),

        new("lone-heads-and-a-structural-family",
            "a lone ordinary head of every parameter-pattern kind whose body opens a library, a lone empty written head "
            + "(Q-46), a lone literal head whose body opens a library (a one-branch family that owns no open), and a family of "
            + "list heads holding a collector inside an argument (Q-47) (rows `22`, `42`, `10`, `6`)",
            "Library = { public Base = 10 }\nShift(x, (y, z), [w], *rest) = {\n    open Library\n    Base + x + y + z + w + rest.count\n}\n"
            + "Answer() = 42\nZero(0) = {\n    open Library\n    Base\n}\nTotal([]) = 0\nTotal([head, *rest]) = head + Total(rest)\n"
            + "Shift(1, (2, 3), [4], 5, 6)\nAnswer()\nZero(0)\nTotal([1, 2, 3])"),
    ];

    private static readonly Lazy<IReadOnlyList<ClauseGroupComparison>> LazyComparisons = new(static () =>
        Witnesses.SelectMany(Collect).ToList().AsReadOnly());

    /// <summary>Every compared group of every witness, witnesses in order and each witness's groups as the parser grouped them.</summary>
    public static IReadOnlyList<ClauseGroupComparison> Comparisons => LazyComparisons.Value;

    /// <summary>
    /// The groups of one witness, read from the parser's own grouping call. Throws when the witness does not parse
    /// cleanly, when it has no groups, or when a clause or result has no Lean
    /// spelling (<see cref="NotSupportedException"/> from the encoder): a witness is never approximated.
    /// </summary>
    public static IReadOnlyList<ClauseGroupComparison> Collect(ClauseGroupingWitness witness)
    {
        var observations = new ClauseGroupObservations();
        var parsed = Parser.ParseSyntaxObservingClauseGroups(witness.Source, observations);
        if (parsed.Diagnostics.Count > 0)
            throw new InvalidOperationException($"the clause-grouping witness '{witness.Id}' does not parse cleanly: {parsed.Diagnostics[0].Message}");
        if (observations.Groups.Count == 0)
            throw new InvalidOperationException($"the clause-grouping witness '{witness.Id}' declares no clause group.");

        return observations.Groups.Select(group => Compare(witness.Id, group)).ToList();
    }

    private static readonly Lazy<CorpusClauseGrouping> LazyCorpus = new(static () => CollectCorpus(LanguageSpecCorpus.AllCases()));

    /// <summary>
    /// THE CORPUS GROUPS: every clause group of every program of the LanguageSpec corpus (<c>conformance/</c>) the parser
    /// accepts, read from the parser's own grouping call exactly as a witness is, with the groups left out and why.
    /// </summary>
    public static CorpusClauseGrouping Corpus => LazyCorpus.Value;

    /// <summary>
    /// The groups of the given LanguageSpec cases. A program whose parse reports an error contributes no group. A group
    /// with no Lean spelling is excluded with its enumerated reason, decided from the group itself; a group of an accepted
    /// program that still fails to encode, or whose head holds a recovery placeholder, throws.
    /// </summary>
    public static CorpusClauseGrouping CollectCorpus(IEnumerable<SpecCase> cases)
    {
        int programs = 0, rejected = 0, rejectedGroups = 0;
        var comparisons = new List<ClauseGroupComparison>();
        var exclusions = new List<ClauseGroupExclusion>();
        foreach (var specCase in cases)
        {
            programs++;
            var program = $"{FrontEndDecisionCorpus.LanguageSpecCorpus}/{specCase.Id}";
            var observations = new ClauseGroupObservations();
            if (Parser.ParseSyntaxObservingClauseGroups(specCase.Source, observations).HasErrors)
            {
                rejected++;
                rejectedGroups += observations.Groups.Count;
                continue;
            }

            foreach (var group in observations.Groups)
            {
                if (group.Clauses.Any(static clause => HoldsRecoveryPlaceholder(clause.Pattern)))
                    throw new InvalidOperationException($"{program}: the clause group `{group.Name}` of an accepted program holds a recovered head.");
                if (ExclusionReason(group) is { } reason)
                {
                    exclusions.Add(new(program, group.Name, reason));
                    continue;
                }

                try
                {
                    comparisons.Add(Compare(program, group));
                }
                catch (NotSupportedException error)
                {
                    throw new InvalidOperationException(
                        $"{program}: the clause group `{group.Name}` has no Lean spelling for a reason the comparison does not enumerate: {error.Message}",
                        error);
                }
            }
        }

        return new(programs, rejected, rejectedGroups, comparisons.AsReadOnly(), exclusions.AsReadOnly());
    }

    /// <summary>One group as it is compared: the encoded clauses and the encoded result (the encoder refuses, never approximates).</summary>
    private static ClauseGroupComparison Compare(string program, ObservedClauseGroup group)
    {
        var clauses = string.Join(", ", group.Clauses.Select(static clause =>
            $"⟨{LeanAstEncoder.EncodePattern(clause.Pattern)}, {LeanAstEncoder.EncodeAlgorithm(clause.Body)}⟩"));
        return new(program, group, $"[{clauses}]", LeanAstEncoder.EncodeAlgorithm(group.Grouped));
    }

    /// <summary>Why a group has no Lean spelling, decided from its heads and raw bodies; null when it has one.</summary>
    private static string? ExclusionReason(ObservedClauseGroup group)
    {
        if (group.Clauses.Any(static clause => BindsMeta(clause.Pattern)))
            return MetaBinder;
        if (group.Clauses.Any(static clause => HasUnspellableLiteral(clause.Pattern)))
            return UnspellableLiteral;
        return group.Clauses.Any(static clause => GraceMarkers.Hold(clause.Body)) ? GraceMarker : null;
    }

    private static bool BindsMeta(Pattern pattern) => pattern switch
    {
        Pattern.Bind bind => bind.ParameterKind == ParameterKind.Meta,
        Pattern.SequenceValue(var items) => items.Any(BindsMeta),
        Pattern.ListValue(var items) => items.Any(BindsMeta),
        Pattern.LitInt or Pattern.LitString or Pattern.LitBool => false,
    };

    private static bool HoldsRecoveryPlaceholder(Pattern pattern) => pattern switch
    {
        Pattern.Bind bind => bind.IsRecoveryPlaceholder,
        Pattern.SequenceValue(var items) => items.Any(HoldsRecoveryPlaceholder),
        Pattern.ListValue(var items) => items.Any(HoldsRecoveryPlaceholder),
        Pattern.LitInt or Pattern.LitString or Pattern.LitBool => false,
    };

    private static bool HasUnspellableLiteral(Pattern pattern) => pattern switch
    {
        Pattern.SequenceValue(var items) => items.Any(HasUnspellableLiteral),
        Pattern.ListValue(var items) => items.Any(HasUnspellableLiteral),
        Pattern.LitInt or Pattern.LitString => EncoderRefusesLiteral(pattern),
        Pattern.Bind or Pattern.LitBool => false,
    };

    /// <summary>Ask the encoder about the literal itself so a refusal elsewhere in a head cannot be recorded as a literal exclusion.</summary>
    private static bool EncoderRefusesLiteral(Pattern literal)
    {
        try
        {
            LeanAstEncoder.EncodePattern(literal);
            return false;
        }
        catch (NotSupportedException)
        {
            return true;
        }
    }

    /// <summary>Finds a Grace marker anywhere in a raw clause body.</summary>
    private sealed class GraceMarkers : AstWalker
    {
        private bool _found;

        public static bool Hold(Algorithm body)
        {
            var walker = new GraceMarkers();
            walker.VisitAlgorithm(body);
            return walker._found;
        }

        public override void VisitExpr(Expr expr)
        {
            _found |= expr is Expr.Grace;
            base.VisitExpr(expr);
        }
    }

    /// <summary>
    /// C#'s observation of one group in reviewable form: the group's name and heads, then what grouping made of them — an
    /// ordinary algorithm with its installed parameter patterns and its body's opens, or a family with its own opens and,
    /// per branch in order, the head and the opens its body keeps.
    /// </summary>
    public static string Describe(ObservedClauseGroup group)
    {
        var heads = string.Join(", ", group.Clauses.Select(static clause => Head(clause.Pattern)));
        return group.Grouped switch
        {
            Algorithm.User ordinary =>
                $"{group.Name}: {heads} -> ordinary ({string.Join(", ", ordinary.ParameterPatterns.Select(ParameterText))}), "
                + $"opens [{Opens(ordinary.Opens)}]",
            Algorithm.Conditional family =>
                $"{group.Name}: {heads} -> family, opens [{Opens(family.Opens)}]"
                + string.Concat(family.Branches.Select(static branch =>
                    $" | {Head(branch.Pattern)} opens [{Opens(branch.Body.Opens)}], "
                    + $"parameters [{string.Join(", ", branch.Body.ParameterPatterns.Select(ParameterText))}]")),
            _ => $"{group.Name}: {heads} -> {group.Grouped.GetType().Name}",
        };
    }

    /// <summary>A clause head as written: a top-level sequence pattern is the head's own argument list.</summary>
    private static string Head(Pattern pattern)
        => pattern is Pattern.SequenceValue(var items) ? $"({string.Join(", ", items.Select(PatternText))})" : $"({PatternText(pattern)})";

    private static string PatternText(Pattern pattern) => pattern switch
    {
        Pattern.Bind bind => bind.ParameterKind switch
        {
            ParameterKind.Collecting => "*" + bind.Name,
            ParameterKind.Meta => "meta " + bind.Name,
            _ => bind.Name,
        },
        // The encoder's own number text: KatLang owns number text, and a literal it cannot spell is refused there.
        Pattern.LitInt => LeanAstEncoder.EncodePattern(pattern)[".litInt ".Length..],
        Pattern.LitString(var text) => $"'{text}'",
        Pattern.LitBool(var value) => value ? "true" : "false",
        Pattern.SequenceValue(var items) => $"({string.Join(", ", items.Select(PatternText))})",
        Pattern.ListValue(var items) => $"[{string.Join(", ", items.Select(PatternText))}]",
    };

    private static string ParameterText(ParameterPattern pattern) => pattern switch
    {
        CaptureParameterPattern capture => capture.Kind switch
        {
            ParameterKind.Collecting => "*" + capture.Name,
            ParameterKind.Meta => "meta " + capture.Name,
            _ => capture.Name,
        },
        SequenceValueParameterPattern(var items) => $"({string.Join(", ", items.Select(ParameterText))})",
        ListValueParameterPattern(var items) => $"[{string.Join(", ", items.Select(ParameterText))}]",
        UnpackingParameterPattern(var items) => $"unpacking({string.Join(", ", items.Select(ParameterText))})",
    };

    private static string Opens(IEnumerable<Expr> opens) => string.Join(", ", opens.Select(static open => open switch
    {
        Expr.Resolve(var name) => name,
        Expr.AlgorithmExpr => "{ … }",
        Expr.DotCall { Args: null } path => $"{Opens([path.Target])}.{path.Name}",
        _ => open.GetType().Name,
    }));
}
