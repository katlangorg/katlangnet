using System.Security.Cryptography;
using System.Text;
using System.Text.RegularExpressions;
using KatLang.ParserFuzz;
using Xunit.Abstractions;

namespace KatLang.Tests;

/// <summary>
/// Generates and pins <c>lean/CoreTests/FrontEndDecisionCases.lean</c>: the Lean front-end specification functions
/// checked against the C# front end's own decisions on every program of the four differential corpora
/// (<see cref="SemanticExplorerCorpus"/>, <c>LanguageSpecCorpus</c>, the SEM-2B generated corpus's identity-prelude
/// members and the tutorial's source fences) and on the members of the front-end witnesses
/// (<see cref="FrontEndWitnesses"/>).
///
/// <para>The other generated corpora hand Lean a tree the C# front end already elaborated, so they compare
/// EVALUATION of that tree. This one compares the elaboration decisions themselves: for each classified name the
/// owner chain C# resolved it in and C#'s verdict, guarded as <c>selectOwnedDeclaration chain name == …</c> and
/// <c>elaboratesToParameter chain name == …</c>; for each open head <c>elaborateOpenHead</c>; for each clause family
/// <c>familyLiftingSignature?</c>; for each candidate name of an inferring level <c>shouldTreatAsImplicitParam</c>;
/// for each forwarded binding and each refused forward that names one binding <c>forwardingSource</c>; for each
/// declaring level <c>conflictingOwnedNames</c> and, at each innermost level, <c>validOwnedDeclarations</c>; and
/// <c>liftingSlotRole</c>, as the whole table and at every written slot whose role the pipeline's output shows. See
/// <see cref="FrontEndDecisionCorpus"/> for what counts as C#'s decision and as its input. Separately, for every clause
/// group of the clause-grouping witnesses and of the LanguageSpec programs the parser accepts, Lean's
/// <c>Algorithm.elaborateClauseGroup</c> is applied to the clauses the parser handed to
/// <see cref="Algorithm.ElaborateClauseGroup"/> and must build that call's result (<see cref="ClauseGroupingDifferential"/>,
/// Q-35).</para>
///
/// <para>If a C# decision changes, this test fails (regenerate and review the diff); if Lean's specification
/// function disagrees with the recorded decision, <c>lake build CoreTests</c> fails on the guard.</para>
///
/// Regenerate with:
///   $env:KATLANG_REGENERATE_FRONT_END_DECISIONS = "1"
///   dotnet test .\dotnet\KatLang.slnx --filter FrontEndDecisionLeanArtifact
/// That run writes the artifact and then fails by design (see <see cref="ArtifactRegeneration"/>); review the
/// diff, clear the flag, rerun.
/// </summary>
public class FrontEndDecisionLeanArtifactTests(ITestOutputHelper output)
{
    private const string ArtifactRelativePath = "lean/CoreTests/FrontEndDecisionCases.lean";

    /// <summary>
    /// The supplied positions the role table is compared on: every position of the longest builtin signature and
    /// two surplus positions beyond it.
    /// </summary>
    private static readonly int RolePositions =
        Enum.GetValues<BuiltinId>().Max(static builtin => BuiltinRegistry.GetBuiltin(builtin).PlainSignature.Parameters.Count) + 2;

    [Fact]
    public void GeneratedLeanArtifact_MatchesCurrentFrontEndDecisions()
    {
        var expected = GenerateArtifact();
        var path = Path.Combine(RepoRoot.Find(), ArtifactRelativePath);
        var flag = RegenerationFlags.FrontEndDecisions;

        ArtifactRegeneration.VerifyOrRegenerate(
            flag,
            ArtifactRelativePath,
            regenerate: () => expected,
            verify: () =>
            {
                Assert.True(File.Exists(path),
                    $"{ArtifactRelativePath} is missing. Set {flag}=1 and rerun this test to generate it (that run fails by design).");

                var actual = File.ReadAllText(path).ReplaceLineEndings("\n");
                Assert.True(expected == actual,
                    $"{ArtifactRelativePath} is out of date with the C# front end's current decisions. " +
                    $"Set {flag}=1 and rerun this test to regenerate it (that run fails by design), review the diff, and run " +
                    "`lake build CoreTests` to check the Lean side. " +
                    SemanticExplorerLeanArtifactTests.DescribeFirstDifference(expected, actual));
            },
            afterRegenerating: "run `lake build CoreTests` to check the Lean side");
    }

    /// <summary>
    /// Pins which programs contribute nothing and why. A program leaves the differential only through one of the
    /// enumerated reasons, and the counts move only in a reviewed diff. A reviewed Lean/C# disagreement is excluded
    /// by exact id with its class and a witness; more than a handful is an owner review, not more exclusions.
    /// </summary>
    [Fact]
    public void SkippedPrograms_AreExactlyTheEnumeratedReasons()
    {
        var skipped = FrontEndDecisionCorpus.Programs
            .Where(static program => program.Skip is not null)
            .GroupBy(static program => (program.Corpus, Reason: program.Skip!.Value))
            .ToDictionary(static group => group.Key, static group => group.Count());

        Assert.Equal(
            new Dictionary<(string, FrontEndSkip), int>
            {
                [(FrontEndDecisionCorpus.ExplorerCorpus, FrontEndSkip.SyntaxError)] = ExpectedExplorerSyntaxErrors,
                [(FrontEndDecisionCorpus.LanguageSpecCorpus, FrontEndSkip.SyntaxError)] = ExpectedSpecSyntaxErrors,
                [(FrontEndDecisionCorpus.SemanticGeneratedCorpus, FrontEndSkip.SyntaxError)] = ExpectedSemanticGeneratedSyntaxErrors,
                [(FrontEndDecisionCorpus.TutorialCorpusName, FrontEndSkip.SyntaxError)] = ExpectedTutorialSyntaxErrors,
                [(FrontEndDecisionCorpus.TutorialCorpusName, FrontEndSkip.UnresolvedLoad)] = ExpectedTutorialUnresolvedLoads,
            },
            skipped.Where(static pair => pair.Key.Reason != FrontEndSkip.ReviewedDrift).ToDictionary());

        var known = FrontEndDecisionCorpus.Programs.Select(static program => $"{program.Corpus}/{program.Id}").ToHashSet(StringComparer.Ordinal);
        Assert.All(FrontEndDecisionCorpus.ReviewedDriftById, pair =>
        {
            Assert.True(known.Contains(pair.Key), $"{pair.Key} names no corpus program.");
            Assert.False(string.IsNullOrWhiteSpace(pair.Value.Class), pair.Key);
            Assert.False(string.IsNullOrWhiteSpace(pair.Value.Witness), pair.Key);
        });
        Assert.True(FrontEndDecisionCorpus.ReviewedDriftById.Count <= 5,
            "More than five programs excluded as reviewed drift: this needs an owner review, not more exclusions.");
    }

    private const int ExpectedExplorerSyntaxErrors = 7;
    // 43 since Q-46 (2026-11-28): `two-empty-parameter-lists-are-duplicate-heads` and
    // `empty-parameter-list-beside-a-parameter-clause-is-an-arity-mismatch` are parser rejections.
    // 52 since Q-62: the nine `load-…-reserved` declaration cases of `reserved-load-name.json` are
    // parser rejections (`bare-load-has-no-value` is the detector's, so it is not counted here).
    // 53 since the Q-48 pin (2026-11-30): `conditional-clause-two-output-rows-beside-one-rejected` is the parser's
    // clause-family rejection, `BranchOutputArityMismatch`.
    // 54 since 2026-12-27: `output-spread-marked-reader-of-a-repeated-name` is the parser's `DuplicateProperty`.
    private const int ExpectedSpecSyntaxErrors = 54;
    private const int ExpectedSemanticGeneratedSyntaxErrors = 4;
    // 4 since Q-62: the tutorial shows one rejected declaration of the reserved name `load`.
    private const int ExpectedTutorialSyntaxErrors = 4;
    private const int ExpectedTutorialUnresolvedLoads = 2;

    /// <summary>
    /// A GROUPED COLLECTOR IS SELECTED BY ITS NAME, pinned occurrence by occurrence (PAR-07, decided 2026-12-16). These
    /// are the programs in which the removed by-shape supply applied or was the local control — the ledger's FD-F1 and
    /// FD-F2, and every spec case written for the decision — each with EVERY forwarding decision of the program: the
    /// level, the callee's name for the input, and its source. A closed body with no binding of the name shows
    /// <c>Unavailable</c> (the reference stays bare), a body inside an owner that binds it shows <c>Captured</c> at that
    /// owner's depth, and a body that binds it itself shows <c>Own</c>. A caller's differently named collector is never
    /// a read: the collector throws on a lifted call that reads any name its callee did not request, so a
    /// reintroduced substitution fails the whole corpus before it could change a line here. A new occurrence, or one of
    /// another class, is a reviewed diff here, never a regenerated guard.
    /// </summary>
    [Fact]
    public void GroupedCollectorInputs_AreSelectedByName_AtTheReviewedOccurrences()
    {
        string[] reviewed =
        [
            .. GroupedCollectorSpecCases.Select(static id => $"{FrontEndDecisionCorpus.LanguageSpecCorpus}/{id}"),
            .. from witness in FrontEndWitnesses.All
               where GroupedCollectorWitnesses.Contains(witness.Id)
               from member in witness.Members
               select $"{FrontEndDecisionCorpus.WitnessCorpus}/{member.Id}",
        ];
        Assert.Equal(GroupedCollectorWitnesses.Length, FrontEndWitnesses.All.Count(static witness => GroupedCollectorWitnesses.Contains(witness.Id)));

        var programs = FrontEndDecisionCorpus.Programs.ToDictionary(static program => $"{program.Corpus}/{program.Id}", StringComparer.Ordinal);
        var hits = (from id in reviewed
                    let program = programs[id]
                    from level in program.Levels
                    from source in level.Forwardings
                    select $"{id} level {level.Index}: {source.Kind} {source.Name}{(source.Kind == FrontEndForwardingKind.Captured ? $" at {source.Level}" : "")}").ToArray();
        Assert.All(reviewed, id => Assert.True(programs[id].Skip is null, id));
        // The whole observed list, untruncated, for the review of a diff below.
        foreach (var hit in hits)
            output.WriteLine(hit);

        Assert.Equal(
            [
                "spec/forwarding-single-collector-by-shape level 2: Unavailable xs",
                "spec/forwarding-grouped-collector-by-the-same-name level 2: Own xs",
                // `forwarding-grouped-collector-by-an-explicit-call` writes its call: nothing is forwarded.
                "spec/forwarding-grouped-collector-from-an-enclosing-binding level 4: Captured xs at 1",
                "spec/forwarding-grouped-collector-from-an-enclosing-binding level 4: Captured xs at 1",
                "spec/forwarding-grouped-collector-takes-a-fixed-binding-whole level 3: Captured xs at 1",
                "spec/forwarding-grouped-collector-own-binding-is-nearest level 3: Own xs",
                "spec/forwarding-grouped-collector-property-is-never-a-source level 3: Unavailable xs",
                "spec/forwarding-grouped-collector-into-an-inferring-body level 3: Forwarded xs",
                "witness/differently-named-collector-supplies-nothing level 2: Unavailable xs",
                "witness/differently-named-collector-supplies-nothing/alpha-rename level 2: Unavailable w2",
                "witness/differently-named-collector-supplies-nothing/declaration-reorder level 1: Unavailable xs",
                "witness/differently-named-collector-supplies-no-sequence-group level 2: Unavailable xs",
                "witness/differently-named-collector-supplies-no-sequence-group/alpha-rename level 2: Unavailable w2",
                "witness/differently-named-collector-supplies-no-sequence-group/declaration-reorder level 1: Unavailable xs",
                "witness/same-named-collector-is-the-own-read level 2: Own xs",
                "witness/same-named-collector-is-the-own-read/alpha-rename level 2: Own w2",
                "witness/same-named-collector-is-the-own-read/declaration-reorder level 1: Own xs",
                "witness/enclosing-binding-supplies-the-grouped-collector level 3: Captured xs at 1",
                "witness/enclosing-binding-supplies-the-grouped-collector/alpha-rename level 3: Captured w2 at 1",
                "witness/enclosing-binding-supplies-the-grouped-collector/declaration-reorder level 2: Captured xs at 1",
            ],
            hits);
    }

    /// <summary>The spec cases of the by-name decision for a grouped collector (see the test above), in corpus order.</summary>
    private static readonly string[] GroupedCollectorSpecCases =
    [
        "forwarding-single-collector-by-shape",
        "forwarding-grouped-collector-by-the-same-name",
        "forwarding-grouped-collector-by-an-explicit-call",
        "forwarding-grouped-collector-from-an-enclosing-binding",
        "forwarding-grouped-collector-takes-a-fixed-binding-whole",
        "forwarding-grouped-collector-own-binding-is-nearest",
        "forwarding-grouped-collector-property-is-never-a-source",
        "forwarding-grouped-collector-into-an-inferring-body",
    ];

    /// <summary>The witnesses of the by-name decision for a grouped collector: the four that showed the by-shape supply.</summary>
    private static readonly string[] GroupedCollectorWitnesses =
    [
        "differently-named-collector-supplies-nothing",
        "differently-named-collector-supplies-no-sequence-group",
        "same-named-collector-is-the-own-read",
        "enclosing-binding-supplies-the-grouped-collector",
    ];

    /// <summary>
    /// The decisions each witness was written to show, as a reader checks them against the language rules: every slot
    /// role the output shows, every forwarding read, every refused forward and what it is attributed to. Hand-written,
    /// never regenerated.
    /// </summary>
    private static readonly IReadOnlyDictionary<string, string[]> WitnessDecisions = new Dictionary<string, string[]>
    {
        // `Use = Pick(1, Inc)` is `Use(x) = Pick(1, Inc(x))`.
        ["family-argument-is-a-value"] =
        [
            "Value: Pick [Family] position 1 <- Inc",
            "read in (): x Forwarded",
        ],
        // `Use = Apply(Inc, 4)` keeps `Inc` and gains no parameter.
        ["user-argument-keeps-the-callable"] =
        [
            "Callable: Apply [User] position 0 <- Inc",
            "Callable: Keep [User] position 0 <- Inc",
        ],
        // `f(Inc)` keeps `Inc` although `Twice` binds its `x`; the root row's `Twice(Run, 3)` keeps `Run`.
        ["dynamic-callee-keeps-the-callable"] =
        [
            "Callable: f [Dynamic] position 0 <- Inc",
            "Callable: Twice [User] position 0 <- Run",
        ],
        // `Use = abs(Inc)` is `Use(x) = abs(Inc(x))`.
        ["strict-value-argument-is-a-value"] =
        [
            "Value: abs [StrictValue] position 0 <- Inc",
            "Value: abs [StrictValue] position 0 <- Lit",
            "read in (): x Forwarded",
        ],
        // `Lifted = Abs(Inc)` is `Lifted(x) = Abs(Inc(x))`; `Kept = Held(Inc)` keeps `Inc`.
        ["alias-takes-its-targets-kind"] =
        [
            "Value: Abs [StrictValue] position 0 <- Inc",
            "Callable: Held [User] position 0 <- Inc",
            "read in (): x Forwarded",
        ],
        // `Late` keeps both references after the spread; `Wide` and `Early` each lift `Inc` and gain `x`.
        ["spread-ends-known-positions"] =
        [
            "Callable: reduce [builtin reduce] position 1 after a spread <- Add",
            "Callable: reduce [builtin reduce] position 2 after a spread <- Inc",
            "Value: take [builtin take] position 1 after a spread <- Inc",
            "Callable: reduce [builtin reduce] position 1 <- Add",
            "Value: reduce [builtin reduce] position 2 <- Inc",
            "read in (): x Forwarded",
            "read in (): x Forwarded",
        ],
        // `Inc.Apply(4)` is `Apply(Inc, 4)`; `Inc.Pick(2)` is `Pick(Inc(x), 2)` in `Lifted(x)`.
        ["fallback-receiver-is-slot-zero"] =
        [
            "Callable: Apply [User] position 0 <- Inc",
            "Value: Pick [Family] position 0 <- Inc",
            "read in (): x Forwarded",
        ],
        ["runtime-receiver-decides-nothing"] = ["Callable: .Go [Dynamic] position 0 <- Inc"],
        ["one-unbound-name-among-several"] = ["unavailable in (x): k"],
        ["two-unbound-names-share-one-refusal"] = ["unattributed: 1 bare reference, 2 unbound names"],
        ["bare-forwarding-reports-each-parameter"] =
        [
            "unavailable in (p): q",
            "unavailable in (p): r",
            "bare forwarding of Mix: 2 reports, attributed [q, r]",
        ],
        // `Use(*items)` binds no `xs`: `Get` stays bare and nothing is read (formerly `items`, by shape).
        ["differently-named-collector-supplies-nothing"] = ["unavailable in (items): xs"],
        ["member-calls-and-bare-forwarding"] =
        [
            "Callable: .Mix [User] position 0 <- Inc",
            "Callable: .Mix [User] position 0 <- Inc",
            "Value: .Abs [StrictValue] position 0 <- Inc",
            "read in (): x Forwarded",
            "unavailable in (p): q",
            "bare forwarding of Mix: 2 reports, attributed [q]",
        ],
        ["differently-named-collector-supplies-no-sequence-group"] = ["unavailable in (items): xs"],
        ["same-named-collector-is-the-own-read"] = ["read in (xs): xs Own"],
        // `Outer`'s `xs` is the read, one level out (formerly `Use`'s own `items`, by shape).
        ["enclosing-binding-supplies-the-grouped-collector"] = ["read in (items): xs captured at 1"],
    };

    [Fact]
    public void Witnesses_ShowTheReviewedDecisions()
    {
        Assert.Equal(FrontEndWitnesses.All.Select(static witness => witness.Id).Order(StringComparer.Ordinal),
            WitnessDecisions.Keys.Order(StringComparer.Ordinal));
        Assert.All(FrontEndWitnesses.All, witness =>
        {
            Assert.False(string.IsNullOrWhiteSpace(witness.Shows), witness.Id);
            var program = Witness(witness.Id);
            Assert.True(program.Skip is null, witness.Id);
            Assert.Equal(WitnessDecisions[witness.Id], Decisions(program));
        });
    }

    /// <summary>
    /// THE MEMBER RELATION of a witness, as the SEM-2B corpus states it for its own members: the alpha-rename shows the
    /// base member's decisions name for name under the rename map, and the declaration-reorder shows them unchanged —
    /// a front-end decision is a decision about bindings, and neither transformation changes one. The alpha-rename
    /// must also rename EVERY name the base program binds.
    /// </summary>
    [Fact]
    public void Witnesses_KeepTheirDecisionsUnderRenamingAndReordering()
    {
        Assert.All(FrontEndWitnesses.All, witness =>
        {
            var map = witness.RenameMap;
            Assert.NotEmpty(map);
            Assert.Equal(map.Count, map.Values.Distinct(StringComparer.Ordinal).Count());
            var members = witness.Members;
            Assert.Equal([SemanticMember.BaseRole, SemanticMember.AlphaRenameRole, SemanticMember.DeclarationReorderRole],
                members.Select(static member => member.Role));
            Assert.All(members, member => Assert.True(Witness(member.Id).Skip is null, member.Id));
            Assert.True(witness.Declarations.Count >= 2, $"{witness.Id}: a declaration-reorder needs two root declarations.");
            Assert.NotEqual(members[0].Source, members[2].Source);

            var renamedTokens = Lexer.Tokenize(members[1].Source).Tokens
                .Where(static token => token.Kind == TokenKind.Identifier)
                .Select(token => members[1].Source.Substring(token.Position, token.Length))
                .ToHashSet(StringComparer.Ordinal);
            Assert.DoesNotContain(map.Keys, renamedTokens.Contains);
            Assert.All(map.Values, fresh => Assert.Contains(fresh, renamedTokens));

            string Renamed(string name) => map.GetValueOrDefault(name, name);
            var baseMember = Witness(members[0].Id);
            Assert.Equal(Decisions(baseMember, Renamed).Order(StringComparer.Ordinal),
                Decisions(Witness(members[1].Id)).Order(StringComparer.Ordinal));
            Assert.Equal(Decisions(baseMember).Order(StringComparer.Ordinal),
                Decisions(Witness(members[2].Id)).Order(StringComparer.Ordinal));
        });
    }

    private static FrontEndProgram Witness(string id)
        => FrontEndDecisionCorpus.Programs.Single(program => program.Corpus == FrontEndDecisionCorpus.WitnessCorpus && program.Id == id);

    /// <summary>
    /// The lifting and forwarding decisions of one program, one line each, with every written name passed through
    /// <paramref name="rename"/>: the slot roles shown, the forwarding reads and refusals by the names their level binds,
    /// and what was left unattributed.
    /// </summary>
    private static IReadOnlyList<string> Decisions(FrontEndProgram program, Func<string, string>? rename = null)
    {
        string Name(string name) => name.StartsWith('.') ? "." + Name(name[1..]) : rename?.Invoke(name) ?? name;
        var lines = new List<string>();
        foreach (var role in program.SlotRoles)
        {
            var kind = role.Kind.Kind == LiftingCalleeKind.Builtin ? $"builtin {role.Kind.Builtin}" : role.Kind.Kind.ToString();
            lines.Add($"{role.Role}: {Name(role.Callee)} [{kind}] position {role.Position}{(role.PositionKnown ? "" : " after a spread")} <- {Name(role.Reference)}");
        }

        foreach (var level in program.Levels)
        {
            var binds = $"({string.Join(", ", level.Parameters.Select(Name))})";
            foreach (var forwarding in level.Forwardings)
            {
                lines.Add(forwarding.Kind switch
                {
                    FrontEndForwardingKind.Unavailable => $"unavailable in {binds}: {Name(forwarding.Name)}",
                    FrontEndForwardingKind.Captured => $"read in {binds}: {Name(forwarding.Name)} captured at {forwarding.Level}",
                    _ => $"read in {binds}: {Name(forwarding.Name)} {forwarding.Kind}",
                });
            }
        }

        if (program.Lifts.MultiNameRefusals > 0)
            lines.Add($"unattributed: {program.Lifts.MultiNameRefusals} bare reference, {program.Lifts.MultiNameRefusalNames} unbound names");
        foreach (var refusal in program.BareRefusals)
            lines.Add($"bare forwarding of {Name(refusal.Callee)}: {refusal.Reports} reports, attributed [{string.Join(", ", refusal.Attributed.Select(Name))}]");
        return lines;
    }

    /// <summary>
    /// WHAT THE OUTPUT SHOWS ABOUT SLOT ROLES, pinned: every supplied slot of every written call falls in exactly one
    /// class, no written call is lost between detection and the complete tree, and the roles shown reach every callee
    /// kind, both roles, and positions known and after a spread.
    /// </summary>
    [Fact]
    public void SlotRoles_AreShownForEveryCalleeKindAndRole()
    {
        var guarded = FrontEndDecisionCorpus.Programs.Where(static program => program.Skip is null).ToList();
        var totals = Totals.Of(FrontEndDecisionCorpus.Programs);
        Assert.Equal(0, totals.NoFinalCounterpartSlots);
        Assert.Equal(totals.WrittenPositions,
            totals.ShownValue + totals.ShownCallable + totals.RefusedOrCallable + totals.NoRoleSensitiveReference + totals.CalleeNotRead
            + totals.PositionNotRead + totals.ReceiverOutsideSupply + totals.SynthesizedCallSlots + totals.NoFinalCounterpartSlots);
        Assert.All(guarded, static program => Assert.Equal(program.WrittenPositions, program.SlotOutcomes.Values.Sum()));
        Assert.Equal(totals.ShownValue + totals.ShownCallable, guarded.Sum(static program => program.SlotRoles.Count));

        var shown = guarded.SelectMany(static program => program.SlotRoles).ToList();
        Assert.Equal(Enum.GetValues<LiftingCalleeKind>().Order(), shown.Select(static role => role.Kind.Kind).Distinct().Order());
        foreach (var kind in Enum.GetValues<LiftingCalleeKind>())
        {
            // A family and a strict-value callee give every slot the value role, a user and a dynamic callee the
            // callable role; a builtin gives both.
            var roles = shown.Where(role => role.Kind.Kind == kind).Select(static role => role.Role).Distinct().Order().ToArray();
            Assert.Equal(kind switch
            {
                LiftingCalleeKind.Family or LiftingCalleeKind.StrictValue => [LiftingRole.Value],
                LiftingCalleeKind.User or LiftingCalleeKind.Dynamic => [LiftingRole.Callable],
                _ => new[] { LiftingRole.Value, LiftingRole.Callable },
            }, roles);
        }

        Assert.Contains(shown, static role => !role.PositionKnown && role.Role == LiftingRole.Value);
        Assert.Contains(shown, static role => !role.PositionKnown && role.Role == LiftingRole.Callable);

        Assert.Equal(0, totals.CalleeNotRead);
        Assert.True(totals.ReportedValue >= 3);
    }

    /// <summary>
    /// FD-P1: promotion is decided at DETECTION, on declarations no pass has classified, so its Lean probe is asked over
    /// the resolved tree BEFORE exposure classification. <see cref="ExposureSensitivePromotions"/> lists the probes that
    /// depend on it. The list is the result of a Lean control, not of a C# criterion, and the artifact maintains that
    /// control: wherever the complete pipeline's tree, after exposure classification, prints differently, every tree
    /// probe is asked over it as well (<c>afterExposureAt</c>), and <c>lake build CoreTests</c> requires a local-only
    /// refusal for exactly the listed probes and the detection answer for every other one. So the Lean side fails when a
    /// listed probe stops being exposure-sensitive and when an unlisted one becomes so. This test pins what C# can check:
    /// each entry is a guarded resolved probe over an encoded tree; that tree holds no local-only exposure, while the
    /// program's complete tree, which the control reads, does; the 56 probes are emitted as 54 guard lines, because two
    /// blocks each name two listed programs; and no encoded tree the probes read holds a local-only exposure. A listed
    /// program removed from its corpus, renamed or no longer asked there fails here.
    /// </summary>
    [Fact]
    public void Promotion_FindsDeclarationsBeforeExposureClassifiesThem()
    {
        Assert.Equal(56, ExposureSensitivePromotions.Length);
        Assert.Equal(ExposureSensitivePromotions.Length, ExposureSensitivePromotions.Distinct().Count());
        Assert.Equal(
            new Dictionary<string, int> { [FrontEndDecisionCorpus.ExplorerCorpus] = 2, [FrontEndDecisionCorpus.LanguageSpecCorpus] = 54 },
            ExposureSensitivePromotions.GroupBy(static entry => entry.Program[..entry.Program.IndexOf('/')]).ToDictionary(static corpus => corpus.Key, static corpus => corpus.Count()));

        Assert.All(ExposureSensitivePromotions, entry =>
        {
            var program = ListedProgram(entry.Program);
            Assert.Null(program.Skip);
            var level = program.Levels[entry.Level];
            Assert.Equal(SiteKind.Tree, PromotionSite(program, level));
            var promotion = Assert.Single(level.Promotions, promotion => promotion.Name == entry.Name);
            Assert.Equal(FrontEndPromotionClass.Resolves, promotion.Class);

            var afterExposure = LeanAstEncoder.EncodeProgram(SourceProvenance.ParseAllowingDiagnostics(program.Source).Root);
            Assert.True(HoldsLocalOnlyExposure(afterExposure), $"{entry.Program}: the complete pipeline's tree holds no local-only exposure.");
            Assert.True(afterExposure == program.ClassifiedTree, $"{entry.Program}: the control does not read the complete pipeline's tree.");
            Assert.True(HasExposureControl(program), $"{entry.Program}: the classified tree prints as the detected one, so the artifact asks no control.");
        });

        Assert.All(FrontEndDecisionCorpus.Programs.Where(static program => program.Tree is not null), static program =>
            Assert.False(HoldsLocalOnlyExposure(program.Tree!), $"{program.Corpus}/{program.Id}: an encoded tree holds a local-only exposure."));
        AssertExposureGuards(GenerateArtifact());
    }

    private static void AssertExposureGuards(string artifact)
    {
        // Read both guards and the membership comments from the emitted blocks. Collector metadata alone would
        // still describe 56 probes if the generator stopped emitting a detector guard beside its control.
        var occurrences = new List<(string Program, int Level, string Name)>();
        var shared = new List<string[]>();
        var guardLines = 0;
        var refusal = new Regex(@"^#guard afterExposureAt (p\d+)_c(\d+) ""([^""]+)"" == \.refusedLocalOnly", RegexOptions.Multiline);
        foreach (var block in artifact.Split("\n\n"))
        {
            var matches = refusal.Matches(block);
            if (matches.Count == 0)
                continue;

            var lines = block.Split('\n');
            var members = BlockMembers(lines);
            foreach (Match match in matches)
            {
                var name = match.Groups[3].Value;
                var level = int.Parse(match.Groups[2].Value, System.Globalization.CultureInfo.InvariantCulture);
                Assert.Contains(match.Value, lines); // Exactly one probe per named member, with no -- xN multiplier.
                Assert.Contains($"#guard promotesIn {match.Groups[1].Value}_s{level} \"{name}\" == some false", lines);
                occurrences.AddRange(members.Select(member => (member, level, name)));
                if (members.Length > 1)
                    shared.Add(members);
            }
            guardLines += matches.Count;
        }
        Assert.Equal(ExposureSensitivePromotions.Order(), occurrences.Order());
        Assert.Equal(54, guardLines);
        Assert.Equal(
            [
                ["spec/open-local-only-through-reference", "spec/exposure-shape-member-open-of-reference-row-capture-outside"],
                ["spec/open-local-only-enclosing-level", "spec/exposure-shape-member-enclosing-open-row-capture-outside"],
            ],
            shared);
    }

    /// <summary>
    /// The programs an emitted block names, each <c>corpus/id</c>: its header's program, then those of its membership
    /// comments (the <c>--   </c> lines). The block's guards count once for each of them, in that program's corpus.
    /// </summary>
    private static string[] BlockMembers(string[] lines)
        => lines.Where(static line => line.StartsWith("--   ", StringComparison.Ordinal))
            .SelectMany(static line => line[5..].Split(", "))
            .Prepend(lines[0][3..lines[0].IndexOf(':')]).ToArray();

    private static readonly Regex ControlGuard = new(
        @"^#guard afterExposureAt (?<block>p\d+)_c(?<level>\d+) (?<name>""[^""]+"") == \.(?<answer>\w+)(?<multiplicity> -- x(?<copies>\d+))?$");

    /// <summary>
    /// The detector guard an FD-P1 control guard re-asks, as the generator emits it: the same level and name over the
    /// detected tree (site <c>_s</c> for <c>_c</c>), with the detection answer the control's expectation stands for:
    /// <c>promotesIn … == some false</c> beside a refusal or a resolved name, <c>== some true</c> beside a promoted one,
    /// <c>ambiguousAt</c> beside an ambiguous one. Both guards represent the same number of occurrences.
    /// </summary>
    private static string? DetectorGuard(Match match)
    {
        var probe = $"{match.Groups["block"].Value}_s{match.Groups["level"].Value} {match.Groups["name"].Value}";
        var detector = match.Groups["answer"].Value switch
        {
            "refusedLocalOnly" or "resolved" => $"#guard promotesIn {probe} == some false",
            "promoted" => $"#guard promotesIn {probe} == some true",
            "ambiguous" => $"#guard ambiguousAt {probe}",
            _ => null,
        };
        return detector is null ? null : detector + match.Groups["multiplicity"].Value;
    }

    // RenderProgram prints each encoded tree on the line following its definition.
    private static string? EmittedTreeBody(string[] lines, string name)
    {
        var index = Array.IndexOf(lines, $"def {name} : Expr :=");
        return index >= 0 && index + 1 < lines.Length ? lines[index + 1] : null;
    }

    // An answering guard can also succeed over the detector's tree.
    private static bool HasPairedExposureSites(string[] lines, Match match)
    {
        var block = match.Groups["block"].Value;
        var level = match.Groups["level"].Value;
        if (EmittedTreeBody(lines, $"{block}_tree") is not { } detected
            || EmittedTreeBody(lines, $"{block}_classified") is not { } classified || detected == classified)
            return false;

        const string site = " : Option (Algorithm × EvalCtx) := treeSite ";
        var detectorPrefix = $"def {block}_s{level}{site}{block}_tree ";
        var detector = Array.Find(lines, line => line.StartsWith(detectorPrefix, StringComparison.Ordinal));
        return detector is not null && lines.Contains($"def {block}_c{level}{site}{block}_classified {detector[detectorPrefix.Length..]}");
    }

    /// <summary>
    /// THE FD-P1 CONTROL AS EMITTED, by program (<c>corpus/id</c>): in each block of <paramref name="artifact"/>, every
    /// <c>afterExposureAt</c> guard emitted beside the detector guard it re-asks (<see cref="DetectorGuard"/>), with its
    /// <c> -- xN</c> multiplicity, counted for every program the block names (<see cref="BlockMembers"/>). A control
    /// guard whose detector guard the block does not emit counts nothing, and a program whose block emits no pair is
    /// absent. Both sites must read the same path in their respective, differently printed trees. The collector's record
    /// (<see cref="Totals"/>) would still describe a control the generator stopped emitting.
    /// </summary>
    private static Dictionary<string, EmittedControl> EmittedControls(string artifact)
    {
        var controls = new Dictionary<string, EmittedControl>(StringComparer.Ordinal);
        foreach (var block in artifact.Split("\n\n"))
        {
            var lines = block.Split('\n');
            var emitted = default(EmittedControl);
            foreach (var line in lines.Where(static text => text.StartsWith("#guard afterExposureAt ", StringComparison.Ordinal)))
            {
                var match = ControlGuard.Match(line);
                if (!match.Success || DetectorGuard(match) is not { } detector || !lines.Contains(detector)
                    || !HasPairedExposureSites(lines, match))
                    continue;

                var copies = match.Groups["copies"].Success
                    ? int.Parse(match.Groups["copies"].Value, System.Globalization.CultureInfo.InvariantCulture)
                    : 1;
                emitted = match.Groups["answer"].Value == "refusedLocalOnly"
                    ? emitted with { Refused = emitted.Refused + copies }
                    : emitted with { Answering = emitted.Answering + copies };
            }

            if (emitted == default)
                continue;
            foreach (var member in BlockMembers(lines))
            {
                var known = controls.GetValueOrDefault(member);
                controls[member] = new(known.Answering + emitted.Answering, known.Refused + emitted.Refused);
            }
        }

        return controls;
    }

    /// <summary>
    /// The FD-P1 control pairs a program's block emits, by the control's expectation: the answer the probe gave at
    /// detection, or a local-only refusal (a probe <see cref="ExposureSensitivePromotions"/> lists).
    /// </summary>
    private readonly record struct EmittedControl(int Answering, int Refused);

    private static FrontEndProgram ListedProgram(string id)
        => FrontEndDecisionCorpus.Programs.Single(program => $"{program.Corpus}/{program.Id}" == id);

    private static bool HoldsLocalOnlyExposure(string encodedTree)
        => encodedTree.Contains("privateLocalProp", StringComparison.Ordinal) || encodedTree.Contains("publicLocalProp", StringComparison.Ordinal);

    /// <summary>
    /// CLAUSE GROUPING, reviewed by hand and never regenerated: what the parser's grouping call made of each witness group,
    /// as a reader checks it against the rules — the whole group classified before anything else (PAT-01), a lone
    /// literal-free head installed as the ordinary algorithm's parameter patterns with each structural kind kept, a family
    /// that owns no open while each branch keeps exactly its own (MOD-05), and branch bodies with no parameter patterns of
    /// their own. The artifact checks the same results against Lean's <c>Algorithm.elaborateClauseGroup</c>.
    /// </summary>
    [Fact]
    public void ClauseGrouping_ShowsTheReviewedGroups()
    {
        Assert.Equal(
            [
                "Quote: (rate) -> ordinary (rate), opens []",
                "PriceFor: (0), (item) -> family, opens [] | (0) opens [Special], parameters [] | (item) opens [], parameters []",
                "Shift: (x, (y, z), [w], *rest) -> ordinary (x, (y, z), [w], *rest), opens [Library]",
                "Answer: () -> ordinary (), opens []",
                "Zero: (0) -> family, opens [] | (0) opens [Library], parameters []",
                "Total: ([]), ([head, *rest]) -> family, opens [] | ([]) opens [], parameters [] | ([head, *rest]) opens [], parameters []",
            ],
            ClauseGroupingDifferential.Comparisons.Select(static comparison => ClauseGroupingDifferential.Describe(comparison.Observed)));
    }

    /// <summary>
    /// The comparison covers the shapes Q-35's grouping rule distinguishes: a lone ordinary head that binds, a lone EMPTY
    /// written head (Q-46), a lone literal head (a family of one branch), and a group of several clauses whose first clause
    /// writes an <c>open</c> beside a sibling that writes none — the inputs on which the historical X-10 leak differs from
    /// the rule. Each witness is a complete program the front end accepts.
    /// </summary>
    [Fact]
    public void ClauseGrouping_CoversTheShapesTheRuleDistinguishes()
    {
        var groups = ClauseGroupingDifferential.Comparisons;
        Assert.Contains(groups, static group => group.Observed.Clauses.Count == 1
            && group.Observed.Grouped is Algorithm.User { ParameterPatterns.Count: > 0 });
        Assert.Contains(groups, static group => group.Observed.Clauses is [{ Pattern: Pattern.SequenceValue { Items.Count: 0 } }]
            && group.Observed.Grouped is Algorithm.User { ParameterPatterns.Count: 0 });
        Assert.Contains(groups, static group => group.Observed.Clauses.Count == 1 && group.IsFamily);
        Assert.Contains(groups, static group => group.Observed.Clauses.Count > 1 && group.HasBranchOpenBesideOpenlessSibling);
        Assert.All(ClauseGroupingDifferential.Witnesses, static witness =>
        {
            Assert.False(string.IsNullOrWhiteSpace(witness.Shows), witness.Id);
            Assert.Empty(SourceProvenance.ParseValid(witness.Source).Diagnostics);
        });
    }

    /// <summary>
    /// A group the Lean core cannot spell is refused, never approximated: a META binder (Lean's <c>Pattern.bind</c> carries
    /// only its collecting flag), a literal that is not a canonical integer, and a body that still holds a Grace marker (the
    /// parser's bodies are raw syntax; parameter detection strips Grace later). Each source is accepted by the front end.
    /// </summary>
    [Theory]
    [InlineData("Twice(meta call) = call.Invoke() + call.Invoke()\nTwice(abs(-3))")]
    [InlineData("Half(1.5) = 1\nHalf(1.5)")]
    [InlineData("Scale(k) = {\n    Times = n~ * k\n    Times(3)\n}\nScale(2)")]
    public void ClauseGrouping_RefusesAGroupWithNoLeanSpelling(string source)
    {
        Assert.Empty(SourceProvenance.ParseValid(source).Diagnostics);
        Assert.Throws<NotSupportedException>(() => ClauseGroupingDifferential.Collect(new("refused", "a group with no Lean spelling", source)));
    }

    [Fact]
    public void ClauseGrouping_ObservesTheHelperBeforeTheParserMarksItsResult()
    {
        const string marked = "Pair(x, y)* = x, y\nPair(1, 2)";
        var parsed = Parser.ParseSyntax(marked);
        Assert.Empty(parsed.Diagnostics);
        Assert.NotNull(Assert.Single(parsed.Root.Properties).Value.OutputSpread);

        var markedGroup = Assert.Single(ClauseGroupingDifferential.Collect(new("marked", "", marked)));
        var plainGroup = Assert.Single(ClauseGroupingDifferential.Collect(new("plain", "", "Pair(x, y) = x, y\nPair(1, 2)")));
        Assert.Null(markedGroup.Observed.Grouped.OutputSpread);
        Assert.Equal(plainGroup.LeanClauses, markedGroup.LeanClauses);
        Assert.Equal(plainGroup.LeanGrouped, markedGroup.LeanGrouped);
    }

    /// <summary>
    /// Observing the grouping changes nothing: an observed parse of every witness has the tree and the diagnostics of the
    /// unobserved one (the record only receives what the grouping call already received and returned).
    /// </summary>
    [Fact]
    public void ClauseGrouping_ObservingTheParseChangesNothing()
    {
        Assert.All(ClauseGroupingDifferential.Witnesses, static witness =>
        {
            var observations = new ClauseGroupObservations();
            var observed = Parser.ParseSyntaxObservingClauseGroups(witness.Source, observations);
            var plain = Parser.ParseSyntax(witness.Source);
            Assert.NotEmpty(observations.Groups);
            Assert.Equal(
                LeanAstEncoder.EncodeProgram(plain.Root, LeanEncodingDomain.SyntaxOnly),
                LeanAstEncoder.EncodeProgram(observed.Root, LeanEncodingDomain.SyntaxOnly));
            Assert.Equal(
                plain.Diagnostics.Select(static diagnostic => (diagnostic.Code, diagnostic.Message, diagnostic.Span)),
                observed.Diagnostics.Select(static diagnostic => (diagnostic.Code, diagnostic.Message, diagnostic.Span)));
        });
    }

    /// <summary>
    /// The LanguageSpec groups the grouping comparison leaves out, pinned: the programs the parser rejects (the same
    /// admission as the decision corpus, so the same count), and the groups with no Lean spelling by reason — the
    /// META-binder groups counted, the others named. A new exclusion, or one for another reason, is a reviewed diff here;
    /// a reason the comparison does not enumerate fails the collection itself.
    /// </summary>
    [Fact]
    public void ClauseGrouping_CorpusExclusionsAreTheEnumeratedReasons()
    {
        var corpus = ClauseGroupingDifferential.Corpus;
        Assert.Equal(LanguageSpec.LanguageSpecCorpus.AllCases().Count, corpus.Programs);
        Assert.Equal(ExpectedSpecSyntaxErrors, corpus.RejectedPrograms);
        Assert.Equal(
            new Dictionary<string, int>
            {
                [ClauseGroupingDifferential.MetaBinder] = ExpectedCorpusMetaBinderGroups,
                [ClauseGroupingDifferential.GraceMarker] = 5,
                [ClauseGroupingDifferential.UnspellableLiteral] = 1,
            },
            corpus.Exclusions.GroupBy(static exclusion => exclusion.Reason).ToDictionary(static reason => reason.Key, static reason => reason.Count()));
        Assert.Equal(
            [
                ("spec/grace-under-explicit-list-rejected", "K", ClauseGroupingDifferential.GraceMarker),
                ("spec/grace-in-branch-deconstruction-rejected", "F", ClauseGroupingDifferential.GraceMarker),
                ("spec/grace-in-branch-nested-block-belongs-to-the-block", "F", ClauseGroupingDifferential.GraceMarker),
                ("spec/grace-on-branch-binder-in-nested-block-rejected", "F", ClauseGroupingDifferential.GraceMarker),
                ("spec/decimal-literal-patterns-match-by-value", "F", ClauseGroupingDifferential.UnspellableLiteral),
                ("spec/hunt-grace-block-inside-closed-branch", "F", ClauseGroupingDifferential.GraceMarker),
            ],
            corpus.Exclusions
                .Where(static exclusion => exclusion.Reason != ClauseGroupingDifferential.MetaBinder)
                .Select(static exclusion => (exclusion.Program, exclusion.Group, exclusion.Reason)));
    }

    // The call-reference and META-capture cases of the LanguageSpec corpus (`Capture(meta call)` and the like); 52 since
    // `algorithm-route-argument-count-permits-binding-reuse` (2026-12-05) added its `Cap(meta r)`, 53 since
    // `exported-property-reads-through-callable-of-its-own-call` (2026-12-06; named `…-refused-through-…` until
    // 2026-12-12) added its own, 55 since HP-32a's portable controls `algorithm-route-value-use-reuses-the-binding` and
    // `algorithm-route-dot-form-reuses-the-binding` (2026-12-07; named `…-refuses-binding-reuse` until 2026-12-12) added
    // theirs, 58 with the three `loop-step-runtime-alias-*` cases of Option S (2026-12-07), and 62
    // with Option S's four further sites (2026-12-08): `runtime-alias-map-callback-projects-when-applied`,
    // `runtime-alias-forwarded-callable-projects-when-called`, `loop-step-extension-runtime-alias-projects-when-the-step-runs`
    // and the inline step's case (renamed `loop-step-inline-algorithm-setup-projects-nothing` by the owner decision of
    // 2026-12-09), 64 with that decision's `loop-step-inline-algorithm-projects-when-the-step-runs` and
    // `loop-step-inline-algorithm-failing-receiver-fails-at-the-first-iteration`, and 65 with the Option 1 witness
    // `loop-step-algorithm-member-admission-waits-for-the-first-iteration` (2026-12-09), HP-32g's loop form, and 75 with
    // the ten `Cap(meta r)` witnesses of owner decision C2-1 (2026-12-10): `dot-algorithm-callee-then-extension`,
    // `dot-algorithm-miss-takes-the-callee-of-a-call-reference`, `loop-step-member-selection-reads-a-runtime-receiver-at-the-setup`,
    // `loop-step-grouped-member-step-reads-its-receiver-at-the-first-iteration`,
    // `loop-step-grouped-algorithm-step-reads-its-receiver-at-the-first-iteration`, the three
    // `loop-step-member-access-is-checked-at-the-first-iteration-*` counts, `runtime-alias-declared-member-is-the-captured-callee`
    // and `runtime-alias-declared-member-after-a-projection-and-an-unused-loop`, and 77 with the two `Capture(meta c)`
    // cases of the inline forwarding carrier (PROP-06, owner decision of 2026-12-16, Option B):
    // `cache-inline-carrier-of-captured-callee-establishes-its-entry` and
    // `cache-inline-carrier-of-computed-reference-evaluates-it-once`, and 85 with the eight `Capture(meta c)` cases of the
    // inline carrier's binding cell (FWD-04, owner decision of 2026-12-17, option (a)): the six
    // `cache-inline-carrier-*-shares-one-receiver` and `cache-inline-carrier-each-occurrence-has-its-own-receiver` programs
    // and the two `cache-inline-carrier-*-belongs-to-the-call` programs. The eight `cache-*-carrier-owner-*`
    // cases (FWD-04, Option B, 2026-12-18) and the seven `cache-collecting-carrier-*` cases
    // (FWD-04, Option A, 2026-12-19) each bind one more `Capture(meta c)` group.
    // `argument-view-interleaves-selector-and-cell` adds one `Capture(meta op)` group.
    // COLL-05 adds three Capture(meta op) groups for the reference, view item and whole view.
    // The three Option E argument-view cases each add one `Capture(meta r)` group.
    // `cache-collecting-exported-carrier` adds one `Capture(meta c)` group.
    // The three `dot-*-ignores-enclosing-parameter` cases over a call reference each add one `Capture(meta op)` group.
    private const int ExpectedCorpusMetaBinderGroups = 111;

    /// <summary>
    /// Coverage ratchet of the LanguageSpec groups: the counts may only be raised (or lowered in a reviewed diff that
    /// removes corpus cases), and the shapes that make them evidence beyond the hand-selected witnesses must stay
    /// reached — literal heads of every kind, a literal beside a binder, a literal or collector inside a structural
    /// argument, a structural argument two levels deep, an ordinary head with an empty structural argument, a family of
    /// three clauses, an <c>open</c> in a later clause only, and the X-10 inputs.
    /// </summary>
    [Fact]
    public void ClauseGrouping_CorpusCoverageCannotSilentlyShrink()
    {
        var groups = ClauseGroupingDifferential.Corpus.Comparisons;
        var families = groups.Where(static group => group.IsFamily).ToList();
        Assert.True(groups.Count >= MinimumCorpusGroups, $"compared LanguageSpec groups {groups.Count} < {MinimumCorpusGroups}");
        Assert.True(families.Count >= MinimumCorpusFamilies, $"compared LanguageSpec families {families.Count} < {MinimumCorpusFamilies}");
        Assert.True(SharedClauseGroups(groups).Count >= MinimumCorpusGuards, $"LanguageSpec grouping guards {SharedClauseGroups(groups).Count} < {MinimumCorpusGuards}");
        Assert.True(groups.Count(static group => !group.IsFamily && group.Observed.Clauses[0].Body.Opens.Count > 0) >= 38);
        Assert.True(groups.Count(static group => group.HasBranchOpenBesideOpenlessSibling) >= 3);

        static IReadOnlyList<Pattern> Arguments(Pattern head) => head is Pattern.SequenceValue(var items) ? items : [head];
        static bool IsLiteral(Pattern pattern) => pattern is Pattern.LitInt or Pattern.LitString or Pattern.LitBool;
        static bool Holds(Pattern pattern, Func<Pattern, bool> predicate) => pattern switch
        {
            Pattern.SequenceValue(var items) => items.Any(item => predicate(item) || Holds(item, predicate)),
            Pattern.ListValue(var items) => items.Any(item => predicate(item) || Holds(item, predicate)),
            Pattern.Bind or Pattern.LitInt or Pattern.LitString or Pattern.LitBool => false,
        };
        static bool AnyHead(ClauseGroupComparison group, Func<Pattern, bool> predicate)
            => group.Observed.Clauses.Any(clause => predicate(clause.Pattern));

        Assert.Contains(families, static group => AnyHead(group, static head => Arguments(head).Any(static argument => argument is Pattern.LitBool)));
        Assert.Contains(families, static group => AnyHead(group, static head => Arguments(head).Any(static argument => argument is Pattern.LitString)));
        Assert.Contains(families, static group => AnyHead(group, static head =>
            Arguments(head).Any(IsLiteral) && Arguments(head).Any(static argument => argument is Pattern.Bind)));
        Assert.Contains(families, static group => AnyHead(group, static head =>
            Arguments(head).Any(argument => argument is Pattern.SequenceValue or Pattern.ListValue && Holds(argument, IsLiteral))));
        Assert.Contains(groups, static group => AnyHead(group, static head => Arguments(head).Any(static argument =>
            argument is Pattern.SequenceValue && Holds(argument, static item => item is Pattern.Bind { ParameterKind: ParameterKind.Collecting }))));
        Assert.Contains(groups, static group => AnyHead(group, static head => Arguments(head).Any(static argument =>
            Holds(argument, static item => item is Pattern.SequenceValue or Pattern.ListValue))));
        Assert.Contains(groups, static group => !group.IsFamily && AnyHead(group, static head => Arguments(head).Any(static argument =>
            argument is Pattern.SequenceValue { Items.Count: 0 } or Pattern.ListValue { Items.Count: 0 })));
        Assert.Contains(families, static group => group.Observed.Clauses.Count > 2);
        Assert.Contains(families, static group => group.Observed.Clauses[0].Body.Opens.Count == 0
            && group.Observed.Clauses.Skip(1).Any(static clause => clause.Body.Opens.Count > 0));
    }

    // The counts of the recount of 2026-12-11 at 2394af51 (ledger FD-11); the floors of 2026-12-08 were 810 groups,
    // 55 families and 527 guards, with a shape floor of 35 ordinary groups that open in their clause (now 38, above).
    private const int MinimumCorpusGroups = 918;
    private const int MinimumCorpusFamilies = 55;
    private const int MinimumCorpusGuards = 567;

    /// <summary>
    /// THE EXPOSURE-SENSITIVE PROMOTION PROBES (ledger FD-P1), by program, level and candidate name: C# resolves the name
    /// through an open at detection, and over the complete pipeline's tree the same probe is refused as a local-only read.
    /// Found by Lean, never by a C# criterion: the control of 2026-11-20 found the first seven, its rerun of 2026-12-01
    /// (at <c>2c8701d2</c>) 43 more, and the control the artifact maintains since 2026-12-02 finds exactly these 56: those
    /// 50, since 2026-12-10 five in LanguageSpec cases added with the owner decision of 2026-12-09 (Option B), and since
    /// 2026-12-27 one in the case of a member cycle beside a marked declaration.
    /// Edit this list only together with the Lean evidence: <c>lake build CoreTests</c> on the regenerated artifact
    /// fails at <c>afterExposureAt</c> for every probe wrongly listed or wrongly left out.
    /// </summary>
    private static readonly (string Program, int Level, string Name)[] ExposureSensitivePromotions =
    [
        // The control of 2026-11-20: the opened member, or its provider, captures an enclosing parameter, so exposure
        // classification makes it local-only.
        ("explorer/special__openLocalOnlyCapturedParamsOutsideOwner", 1, "X"),
        ("spec/open-local-only-member-read-by-inferring-sibling", 4, "X"),
        ("spec/open-local-only-through-reference", 6, "Q"),
        ("spec/open-local-only-enclosing-level", 5, "Q"),
        ("spec/open-block-headed-reference-keeps-requirement", 6, "Q"),
        ("spec/ownership-open-provided-captured-member-read-by-sibling-is-local-only", 4, "X"),
        ("spec/ownership-open-head-between-opener-and-settling-level-charges-the-capture", 5, "X"),

        // The exposure-shape family (2026-11-21): a member, reference or carrier provider opened by a dotted path, through
        // a reference or by an enclosing open, and an inline-block head opened through a reference; the capture in the
        // row or in the member, inside or outside the owner. Two of them share a block with two of the seven above.
        ("spec/exposure-shape-member-dotted-open-row-capture-inside", 5, "Q"),
        ("spec/exposure-shape-member-dotted-open-row-capture-outside", 5, "Q"),
        ("spec/exposure-shape-member-dotted-open-member-capture-inside", 5, "Q"),
        ("spec/exposure-shape-member-dotted-open-member-capture-outside", 5, "Q"),
        ("spec/exposure-shape-member-open-of-reference-row-capture-inside", 6, "Q"),
        ("spec/exposure-shape-member-open-of-reference-row-capture-outside", 6, "Q"),
        ("spec/exposure-shape-member-open-of-reference-member-capture-inside", 6, "Q"),
        ("spec/exposure-shape-member-open-of-reference-member-capture-outside", 6, "Q"),
        ("spec/exposure-shape-member-enclosing-open-row-capture-inside", 5, "Q"),
        ("spec/exposure-shape-member-enclosing-open-row-capture-outside", 5, "Q"),
        ("spec/exposure-shape-member-enclosing-open-member-capture-inside", 5, "Q"),
        ("spec/exposure-shape-member-enclosing-open-member-capture-outside", 5, "Q"),
        ("spec/exposure-shape-reference-dotted-open-row-capture-inside", 6, "Q"),
        ("spec/exposure-shape-reference-dotted-open-row-capture-outside", 6, "Q"),
        ("spec/exposure-shape-reference-dotted-open-member-capture-inside", 6, "Q"),
        ("spec/exposure-shape-reference-dotted-open-member-capture-outside", 6, "Q"),
        ("spec/exposure-shape-reference-open-of-reference-row-capture-inside", 7, "Q"),
        ("spec/exposure-shape-reference-open-of-reference-row-capture-outside", 7, "Q"),
        ("spec/exposure-shape-reference-open-of-reference-member-capture-inside", 7, "Q"),
        ("spec/exposure-shape-reference-open-of-reference-member-capture-outside", 7, "Q"),
        ("spec/exposure-shape-reference-enclosing-open-row-capture-inside", 6, "Q"),
        ("spec/exposure-shape-reference-enclosing-open-row-capture-outside", 6, "Q"),
        ("spec/exposure-shape-reference-enclosing-open-member-capture-inside", 6, "Q"),
        ("spec/exposure-shape-reference-enclosing-open-member-capture-outside", 6, "Q"),
        ("spec/exposure-shape-carrier-dotted-open-row-capture-inside", 6, "Q"),
        ("spec/exposure-shape-carrier-dotted-open-row-capture-outside", 6, "Q"),
        ("spec/exposure-shape-carrier-dotted-open-member-capture-inside", 6, "Q"),
        ("spec/exposure-shape-carrier-dotted-open-member-capture-outside", 6, "Q"),
        ("spec/exposure-shape-carrier-open-of-reference-row-capture-inside", 7, "Q"),
        ("spec/exposure-shape-carrier-open-of-reference-row-capture-outside", 7, "Q"),
        ("spec/exposure-shape-carrier-open-of-reference-member-capture-inside", 7, "Q"),
        ("spec/exposure-shape-carrier-open-of-reference-member-capture-outside", 7, "Q"),
        ("spec/exposure-shape-carrier-enclosing-open-row-capture-inside", 6, "Q"),
        ("spec/exposure-shape-carrier-enclosing-open-row-capture-outside", 6, "Q"),
        ("spec/exposure-shape-carrier-enclosing-open-member-capture-inside", 6, "Q"),
        ("spec/exposure-shape-carrier-enclosing-open-member-capture-outside", 6, "Q"),
        ("spec/exposure-shape-inline-head-open-of-reference-row-capture-inside", 6, "Q"),
        ("spec/exposure-shape-inline-head-open-of-reference-row-capture-outside", 6, "Q"),
        ("spec/exposure-shape-inline-head-open-of-reference-member-capture-inside", 6, "Q"),
        ("spec/exposure-shape-inline-head-open-of-reference-member-capture-outside", 6, "Q"),

        // The bug hunt (2026-11-22).
        ("explorer/special__huntA7Anchor1H05OpenHeadBetween", 5, "X"),
        ("spec/hunt-exposure-opened-member-read-per-call", 4, "Q"),
        ("spec/hunt-anchoring-open-member-and-carried-container", 4, "Q"),

        // The owner decision of 2026-12-09, Option B (2026-12-10): LanguageSpec cases added with it. The opened member,
        // or its provider, captures an enclosing parameter; four of the programs are refused before they run, and
        // `never-passing-read-open-target-step-inside-owner` gives 1. `lake build CoreTests` failed at exactly these
        // five controls while they were unlisted.
        ("spec/open-local-only-through-capture-row-read-outside-refused", 1, "G"),
        ("spec/open-block-headed-reference-read-outside-refused", 6, "Q"),
        ("spec/open-named-reference-read-outside-refused", 6, "Q"),
        ("spec/never-passing-read-open-target-step-inside-owner", 4, "Q"),
        ("spec/never-passing-read-opened-name", 0, "R"),

        // A member cycle beside a marked declaration (2026-12-27): `B* = q.M` reads `q` through `open Lib`, and `Lib`'s
        // `q = B.M` captures the root's inferred `M`. `lake build CoreTests` failed at exactly this control while it was
        // unlisted.
        ("spec/output-spread-marker-in-a-member-cycle", 3, "q"),
    ];

    /// <summary>
    /// COVERAGE RATCHET, corpus by corpus (ledger FD, "Coverage baseline"): no measure of any corpus may fall below its
    /// row of <see cref="CoverageBaseline"/>, so a walk that silently stops reaching a kind of occurrence cannot pass, and
    /// a gain in one corpus never pays for a loss in another, as it did under pooled floors. A shortfall is classified by
    /// the corpus inputs. While the corpus's ids and sources are the ones its row counted
    /// (<see cref="CoverageRow.Fingerprint"/>), the front end, a skip reason or the collector lost coverage on unchanged
    /// programs: an ACCIDENTAL loss, to be fixed. Otherwise the corpus was revised since its row was recorded: a
    /// CORPUS REVISION, whose row is replaced by the observed one the message prints only when the revision removes that
    /// coverage on purpose, with the old and new rows and the reason recorded in the ledger. Gains pass; a recount
    /// raises the rows.
    /// </summary>
    [Fact]
    public void CoverageRatchet_GuardedDecisionsCannotSilentlyShrink()
    {
        var programs = FrontEndDecisionCorpus.Programs;
        var rows = CoverageByCorpus(programs);
        foreach (var corpus in programs.GroupBy(static program => program.Corpus))
        {
            output.WriteLine($"{corpus.Key} coverage: {rows[corpus.Key].ToSource()}");
            output.WriteLine($"{corpus.Key} inputs: {Totals.Of(corpus)}");
        }
        var shortfalls = CoverageShortfalls(CoverageBaseline, rows);
        Assert.True(shortfalls.Count == 0, string.Join(Environment.NewLine, shortfalls));

        var totals = Totals.Of(programs);
        Assert.Equal(0, totals.UnattributedLifts);
        Assert.Equal(0, totals.FinalTreeNoCounterpart);
    }

    /// <summary>
    /// A loss in one corpus is caught although a gain in another pays for it in every pooled count. Nine guarded
    /// tutorial programs lose their coverage, and the same nine programs count again in the explorer, so no pooled
    /// measure falls. (Between the ledger's counts of 2026-11-21 and 2026-12-01 the tutorial's guarded programs did fall,
    /// 184 to 174, while the pooled ones grew, 4,091 to 4,611, and no pooled floor could notice.) The tutorial's own row
    /// fails either way, and names the kind of loss: an ACCIDENTAL loss while its ids and sources are unchanged (a skip
    /// reason swallows the nine), a CORPUS REVISION once the nine are removed from the corpus. The rows compared are the
    /// current ones, so the demonstration does not depend on the recorded baseline.
    /// </summary>
    [Fact]
    public void CoverageRatchet_CatchesALossInOneCorpusThatAGainInAnotherHides()
    {
        var programs = FrontEndDecisionCorpus.Programs;
        var current = CoverageByCorpus(programs);
        var tutorial = current[FrontEndDecisionCorpus.TutorialCorpusName];
        var lost = programs.Where(static program => program.Corpus == FrontEndDecisionCorpus.TutorialCorpusName && program.Skip is null)
            .TakeLast(9).ToHashSet();
        var moved = lost.Select(static program => program with { Corpus = FrontEndDecisionCorpus.ExplorerCorpus, Id = $"moved/{program.Id}" });

        var swallowed = programs.Select(program => lost.Contains(program) ? program with { Skip = FrontEndSkip.UndecidedInference } : program).Concat(moved);
        var revised = programs.Where(program => !lost.Contains(program)).Concat(moved);
        foreach (var (variant, kind) in new[] { (swallowed, "ACCIDENTAL LOSS"), (revised, "CORPUS REVISION") })
        {
            var observed = CoverageByCorpus(variant);
            Assert.Empty(PooledShortfalls(current, observed));
            Assert.All(CoverageMeasures, measure => Assert.Equal(current.Values.Sum(measure.Read), observed.Values.Sum(measure.Read)));

            var shortfall = Assert.Single(CoverageShortfalls(current, observed));
            Assert.StartsWith($"{FrontEndDecisionCorpus.TutorialCorpusName}: {kind}", shortfall, StringComparison.Ordinal);
            Assert.Contains($"guarded programs {tutorial.Guarded - 9} < {tutorial.Guarded}", shortfall, StringComparison.Ordinal);
        }

        // An excluded fence still belongs to the tutorial. Moving it leaves every guarded measure unchanged.
        var skipped = programs.First(static program => program.Corpus == FrontEndDecisionCorpus.TutorialCorpusName && program.Skip is not null);
        var relocated = programs.Select(program => ReferenceEquals(program, skipped)
            ? program with { Corpus = FrontEndDecisionCorpus.ExplorerCorpus, Id = $"moved/{program.Id}" }
            : program);
        var inputLoss = Assert.Single(CoverageShortfalls(current, CoverageByCorpus(relocated)));
        Assert.StartsWith($"{FrontEndDecisionCorpus.TutorialCorpusName}: CORPUS REVISION", inputLoss, StringComparison.Ordinal);
        Assert.Contains($"input programs {tutorial.Programs - 1} < {tutorial.Programs}", inputLoss, StringComparison.Ordinal);
    }

    /// <summary>
    /// FD-P1 CONTROL COVERAGE, corpus by corpus. The reviewed list pins each refusal with its emitted pair
    /// (<see cref="Promotion_FindsDeclarationsBeforeExposureClassifiesThem"/>), but no check pinned the controls that
    /// answer as at detection or the programs the control reads: until the rows counted them from the emitted
    /// detector/control pairs (<see cref="EmittedControls"/>), each loss below passed every check once the artifact was
    /// regenerated. The program that loses its control holds no listed probe, and its block also names a program of
    /// another corpus, which keeps its control. The artifact generated for that variant passes the refusal checks, and
    /// only the row of the corpus whose program lost the control fails, as an ACCIDENTAL LOSS, on exactly the two control
    /// measures. Removing a guard or making the exhibited pair vacuous affects every member of the shared block.
    /// </summary>
    [Fact]
    public void CoverageRatchet_CatchesAControlLossTheRefusalChecksPass()
    {
        const string head = "explorer/special__openLocalOnlyMemberIsASecondProvider";
        const string member = "spec/open-local-only-member-is-a-second-provider";
        var programs = FrontEndDecisionCorpus.Programs;
        var artifact = GenerateArtifact(programs);
        var current = CoverageByCorpus(programs, artifact);
        var blockText = artifact.Split("\n\n").Single(static text => text.Contains("\n#guard afterExposureAt ", StringComparison.Ordinal)
            && BlockMembers(text.Split('\n')).Contains(member));
        var block = blockText.Split('\n');
        var members = BlockMembers(block);
        Assert.Contains(head, members);
        var control = Assert.Single(block, static line => line.StartsWith("#guard afterExposureAt ", StringComparison.Ordinal));
        Assert.EndsWith("== .ambiguous", control, StringComparison.Ordinal);
        Assert.DoesNotContain(ExposureSensitivePromotions, static entry => entry.Program is head or member);

        // The LanguageSpec program's classified tree prints as its detected one, so its block asks no control.
        var lostControl = programs
            .Select(static program => $"{program.Corpus}/{program.Id}" == member ? program with { ClassifiedTree = program.Tree } : program)
            .ToList();
        var lostArtifact = GenerateArtifact(lostControl);
        AssertExposureGuards(lostArtifact);
        var spec = current[FrontEndDecisionCorpus.LanguageSpecCorpus];
        var loss = Assert.Single(CoverageShortfalls(current, CoverageByCorpus(lostControl, lostArtifact)));
        Assert.True(IsControlLoss(loss, FrontEndDecisionCorpus.LanguageSpecCorpus, spec), loss);

        var match = ControlGuard.Match(control);
        Assert.True(match.Success);
        var prefix = match.Groups["block"].Value;
        var site = Assert.Single(block, line => line.StartsWith($"def {prefix}_c{match.Groups["level"].Value} ", StringComparison.Ordinal));
        var detected = EmittedTreeBody(block, $"{prefix}_tree");
        var classified = EmittedTreeBody(block, $"{prefix}_classified");
        Assert.NotNull(detected);
        Assert.NotNull(classified);
        var affected = members.GroupBy(static id => id[..id.IndexOf('/')]).ToArray();
        foreach (var (original, replacement) in new (string, string?)[]
        {
            (control, null),
            (DetectorGuard(match)!, null),
            (control, $"{control} -- x2"),
            (site, site.Replace($"treeSite {prefix}_classified ", $"treeSite {prefix}_tree ", StringComparison.Ordinal)),
            (classified, detected),
        })
        {
            Assert.Single(block, line => line == original);
            var changed = string.Join('\n', block.Select(line => line == original ? replacement : line).OfType<string>());
            Assert.NotEqual(blockText, changed);
            var variant = artifact.Replace(blockText, changed, StringComparison.Ordinal);
            AssertExposureGuards(variant);
            var losses = CoverageShortfalls(current, CoverageByCorpus(programs, variant));
            Assert.Equal(affected.Length, losses.Count);
            foreach (var corpus in affected)
                Assert.Contains(losses, lost => IsControlLoss(lost, corpus.Key, current[corpus.Key], corpus.Count()));
        }

        // Exactly the two control measures fall once per affected program.
        static bool IsControlLoss(string shortfall, string corpus, CoverageRow row, int programsLost = 1)
            => shortfall.StartsWith($"{corpus}: ACCIDENTAL LOSS", StringComparison.Ordinal)
               && shortfall.Contains(
                   $"Below the baseline: FD-P1 controlled programs {row.ControlledPrograms - programsLost} < {row.ControlledPrograms}, " +
                   $"FD-P1 control probes answering as at detection {row.AnsweringControlProbes - programsLost} < {row.AnsweringControlProbes}. ",
                   StringComparison.Ordinal);
    }

    /// <summary>
    /// THE COVERAGE BASELINE (ledger FD, "Coverage baseline"): each corpus's row as recounted on 2026-12-02 at
    /// <c>464e8072</c>, where the decision counts are those of the 2026-12-01 recount at <c>2c8701d2</c>; the two FD-P1
    /// control measures were added on 2026-12-03 at <c>cdff4c52</c>, over the artifact unchanged since <c>e4731b63</c>.
    /// The LanguageSpec and witness rows are the observed rows of 2026-12-16, when every formula input became selected
    /// by its binding name (PAR-07): the LanguageSpec row has gains only (954 programs, fingerprint
    /// <c>2b8e5bf28a693e1f</c> at the recount of 2026-12-11 at <c>2394af51</c>; 987 at <c>c774b636</c>; 994 with the
    /// seven grouped-collector cases of this decision), and the
    /// witness row keeps its 48 programs while nine reads change their source — six that the removed by-shape supply took
    /// from the caller's own collector are unavailable and three come from the enclosing binding (own 12 to 3, captured 0
    /// to 3, unavailable 12 to 18). The explorer row is the observed row of 2026-12-17, with six added specials (2,821
    /// programs, fingerprint <c>14ba50b5792e5f5e</c> before). The ledger's FD "Coverage baseline" records the old rows.
    /// Every other row was observed unchanged.
    /// To update a row, rerun <see cref="CoverageRatchet_GuardedDecisionsCannotSilentlyShrink"/>, whose message prints each failing
    /// corpus's observed row, confirm the loss with <c>scripts/recount-front-end-decisions.py</c> on the regenerated
    /// artifact, and record the revision, the old and new rows and the reason in the ledger in the same change.
    /// </summary>
    private static readonly IReadOnlyDictionary<string, CoverageRow> CoverageBaseline = new Dictionary<string, CoverageRow>(StringComparer.Ordinal)
    {
        [FrontEndDecisionCorpus.ExplorerCorpus] = new(Programs: 2827, Fingerprint: "a7bab4acd3821715", Guarded: 2820, NameOccurrences: 8834,
            ParameterVerdicts: 3287, OpenHeads: 44, ParameterOpenHeads: 0, Families: 57, UnnameableFamilies: 5, ForwardedLevels: 70,
            PromotionsOverChain: 4731, PromotionsOverTree: 42, PromotedNames: 199, ResolvedThroughOpen: 17, AmbiguousProbes: 3,
            ControlledPrograms: 4, AnsweringControlProbes: 7,
            ForwardingOwn: 65, ForwardingCaptured: 2, ForwardingForwarded: 176, ForwardingUnavailable: 2, UnavailableFromBareForwarding: 0,
            CollisionLevels: 121, ConflictingLevels: 0, ValidityChains: 187, ShownValue: 6, ReportedValue: 0, ShownCallable: 251,
            MultiNameRefusals: 0),
        [FrontEndDecisionCorpus.LanguageSpecCorpus] = new(Programs: 994, Fingerprint: "f4cc8e97ea57d20d", Guarded: 941, NameOccurrences: 5253,
            ParameterVerdicts: 1491, OpenHeads: 119, ParameterOpenHeads: 9, Families: 62, UnnameableFamilies: 16, ForwardedLevels: 53,
            PromotionsOverChain: 2148, PromotionsOverTree: 111, PromotedNames: 144, ResolvedThroughOpen: 77, AmbiguousProbes: 5,
            ControlledPrograms: 64, AnsweringControlProbes: 21,
            ForwardingOwn: 28, ForwardingCaptured: 23, ForwardingForwarded: 81, ForwardingUnavailable: 13, UnavailableFromBareForwarding: 5,
            CollisionLevels: 505, ConflictingLevels: 6, ValidityChains: 499, ShownValue: 7, ReportedValue: 0, ShownCallable: 85,
            MultiNameRefusals: 0),
        [FrontEndDecisionCorpus.SemanticGeneratedCorpus] = new(Programs: 744, Fingerprint: "ed157409851cf14a", Guarded: 740, NameOccurrences: 8917,
            ParameterVerdicts: 3318, OpenHeads: 0, ParameterOpenHeads: 0, Families: 22, UnnameableFamilies: 0, ForwardedLevels: 0,
            PromotionsOverChain: 3400, PromotionsOverTree: 0, PromotedNames: 0, ResolvedThroughOpen: 0, AmbiguousProbes: 0,
            ControlledPrograms: 0, AnsweringControlProbes: 0,
            ForwardingOwn: 0, ForwardingCaptured: 0, ForwardingForwarded: 0, ForwardingUnavailable: 0, UnavailableFromBareForwarding: 0,
            CollisionLevels: 81, ConflictingLevels: 2, ValidityChains: 81, ShownValue: 0, ReportedValue: 0, ShownCallable: 12,
            MultiNameRefusals: 0),
        [FrontEndDecisionCorpus.TutorialCorpusName] = new(Programs: 180, Fingerprint: "a13ecf339f1c9021", Guarded: 174, NameOccurrences: 835,
            ParameterVerdicts: 286, OpenHeads: 3, ParameterOpenHeads: 0, Families: 16, UnnameableFamilies: 7, ForwardedLevels: 9,
            PromotionsOverChain: 398, PromotionsOverTree: 5, PromotedNames: 69, ResolvedThroughOpen: 2, AmbiguousProbes: 1,
            ControlledPrograms: 0, AnsweringControlProbes: 0,
            ForwardingOwn: 3, ForwardingCaptured: 2, ForwardingForwarded: 12, ForwardingUnavailable: 0, UnavailableFromBareForwarding: 0,
            CollisionLevels: 12, ConflictingLevels: 0, ValidityChains: 13, ShownValue: 1, ReportedValue: 0, ShownCallable: 20,
            MultiNameRefusals: 0),
        [FrontEndDecisionCorpus.WitnessCorpus] = new(Programs: 48, Fingerprint: "c93fb49fd42b6f09", Guarded: 48, NameOccurrences: 339,
            ParameterVerdicts: 111, OpenHeads: 0, ParameterOpenHeads: 0, Families: 9, UnnameableFamilies: 3, ForwardedLevels: 21,
            PromotionsOverChain: 150, PromotionsOverTree: 6, PromotedNames: 0, ResolvedThroughOpen: 3, AmbiguousProbes: 0,
            ControlledPrograms: 0, AnsweringControlProbes: 0,
            ForwardingOwn: 3, ForwardingCaptured: 3, ForwardingForwarded: 21, ForwardingUnavailable: 18, UnavailableFromBareForwarding: 9,
            CollisionLevels: 3, ConflictingLevels: 0, ValidityChains: 3, ShownValue: 24, ReportedValue: 3, ShownCallable: 36,
            MultiNameRefusals: 3),
    };

    /// <summary>
    /// One corpus's row of the coverage baseline: its programs and a fingerprint of their ids and sources (the INPUTS the
    /// row counted), then the ratchet's measures over its guarded programs (<see cref="CoverageMeasures"/>). The FD-P1
    /// control's two measures are read from the emitted artifact (<see cref="EmittedControls"/>): the programs whose
    /// block asks the control, and its probes that answer as at detection. Its refusals have no floor: the reviewed
    /// list pins each one with its emitted pair (<see cref="Promotion_FindsDeclarationsBeforeExposureClassifiesThem"/>).
    /// </summary>
    private sealed record CoverageRow(
        int Programs,
        string Fingerprint,
        int Guarded,
        int NameOccurrences,
        int ParameterVerdicts,
        int OpenHeads,
        int ParameterOpenHeads,
        int Families,
        int UnnameableFamilies,
        int ForwardedLevels,
        int PromotionsOverChain,
        int PromotionsOverTree,
        int PromotedNames,
        int ResolvedThroughOpen,
        int AmbiguousProbes,
        int ControlledPrograms,
        int AnsweringControlProbes,
        int ForwardingOwn,
        int ForwardingCaptured,
        int ForwardingForwarded,
        int ForwardingUnavailable,
        int UnavailableFromBareForwarding,
        int CollisionLevels,
        int ConflictingLevels,
        int ValidityChains,
        int ShownValue,
        int ReportedValue,
        int ShownCallable,
        int MultiNameRefusals)
    {
        public static CoverageRow Of(IReadOnlyList<FrontEndProgram> programs, IReadOnlyDictionary<string, EmittedControl> controls)
        {
            var totals = Totals.Of(programs);
            var emitted = programs.Select(program => controls.GetValueOrDefault($"{program.Corpus}/{program.Id}")).ToList();
            return new(programs.Count, CorpusFingerprint(programs), totals.Programs, totals.NameOccurrences, totals.ParameterVerdicts,
                totals.OpenHeads, totals.ParameterOpenHeads, totals.Families, totals.UnnameableFamilies, totals.ForwardedLevels,
                totals.PromotionsOverChain, totals.PromotionsOverTree, totals.PromotedNames, totals.ResolvedThroughOpen,
                totals.GuardedAmbiguousOpen, emitted.Count(static control => control != default), emitted.Sum(static control => control.Answering),
                totals.ForwardingOwn, totals.ForwardingCaptured, totals.ForwardingForwarded,
                totals.ForwardingUnavailable, totals.UnavailableFromBareForwarding, totals.CollisionLevels, totals.ConflictingLevels,
                totals.ValidityChains, totals.ShownValue, totals.ReportedValue, totals.ShownCallable, totals.MultiNameRefusals);
        }

        /// <summary>The row as the C# expression a baseline update pastes.</summary>
        public string ToSource()
            => $"new(Programs: {Programs}, Fingerprint: \"{Fingerprint}\", "
                + string.Join(", ", CoverageMeasures.Select(measure => $"{measure.Field}: {measure.Read(this)}")) + ")";
    }

    /// <summary>The ratchet's measures: the name a shortfall reports, the row's field, and how to read it.</summary>
    private static readonly (string Name, string Field, Func<CoverageRow, int> Read)[] CoverageMeasures =
    [
        ("guarded programs", nameof(CoverageRow.Guarded), static row => row.Guarded),
        ("name occurrences", nameof(CoverageRow.NameOccurrences), static row => row.NameOccurrences),
        ("parameter verdicts", nameof(CoverageRow.ParameterVerdicts), static row => row.ParameterVerdicts),
        ("open heads", nameof(CoverageRow.OpenHeads), static row => row.OpenHeads),
        ("parameter-owned open heads", nameof(CoverageRow.ParameterOpenHeads), static row => row.ParameterOpenHeads),
        ("clause families", nameof(CoverageRow.Families), static row => row.Families),
        ("families with no lifting signature", nameof(CoverageRow.UnnameableFamilies), static row => row.UnnameableFamilies),
        ("levels with a forwarded parameter", nameof(CoverageRow.ForwardedLevels), static row => row.ForwardedLevels),
        ("promotion probes over an owner chain", nameof(CoverageRow.PromotionsOverChain), static row => row.PromotionsOverChain),
        ("promotion probes over an encoded tree", nameof(CoverageRow.PromotionsOverTree), static row => row.PromotionsOverTree),
        ("promoted names", nameof(CoverageRow.PromotedNames), static row => row.PromotedNames),
        ("names resolved through an open", nameof(CoverageRow.ResolvedThroughOpen), static row => row.ResolvedThroughOpen),
        ("ambiguous probes", nameof(CoverageRow.AmbiguousProbes), static row => row.AmbiguousProbes),
        ("FD-P1 controlled programs", nameof(CoverageRow.ControlledPrograms), static row => row.ControlledPrograms),
        ("FD-P1 control probes answering as at detection", nameof(CoverageRow.AnsweringControlProbes), static row => row.AnsweringControlProbes),
        ("own forwarding sources", nameof(CoverageRow.ForwardingOwn), static row => row.ForwardingOwn),
        ("captured forwarding sources", nameof(CoverageRow.ForwardingCaptured), static row => row.ForwardingCaptured),
        ("forwarded forwarding sources", nameof(CoverageRow.ForwardingForwarded), static row => row.ForwardingForwarded),
        ("unavailable sources", nameof(CoverageRow.ForwardingUnavailable), static row => row.ForwardingUnavailable),
        ("unavailable sources from bare-forwarding reports", nameof(CoverageRow.UnavailableFromBareForwarding), static row => row.UnavailableFromBareForwarding),
        ("collision-checked levels", nameof(CoverageRow.CollisionLevels), static row => row.CollisionLevels),
        ("levels with a reported collision", nameof(CoverageRow.ConflictingLevels), static row => row.ConflictingLevels),
        ("validity-checked chains", nameof(CoverageRow.ValidityChains), static row => row.ValidityChains),
        ("value roles shown", nameof(CoverageRow.ShownValue), static row => row.ShownValue),
        ("unliftable-family reports", nameof(CoverageRow.ReportedValue), static row => row.ReportedValue),
        ("callable roles shown", nameof(CoverageRow.ShownCallable), static row => row.ShownCallable),
        ("multi-name refusals", nameof(CoverageRow.MultiNameRefusals), static row => row.MultiNameRefusals),
    ];

    /// <summary>
    /// Each corpus's row over <paramref name="programs"/>, with the FD-P1 control read from the artifact the generator
    /// emits for those programs, or from <paramref name="artifact"/>, a variant of that text a test passes.
    /// </summary>
    private static Dictionary<string, CoverageRow> CoverageByCorpus(IEnumerable<FrontEndProgram> programs, string? artifact = null)
    {
        var list = programs.ToList();
        var controls = EmittedControls(artifact ?? GenerateArtifact(list));
        return list.GroupBy(static program => program.Corpus, StringComparer.Ordinal)
            .ToDictionary(static corpus => corpus.Key, corpus => CoverageRow.Of(corpus.ToList(), controls), StringComparer.Ordinal);
    }

    /// <summary>
    /// SHA-256 over program ids and sources in corpus order, truncated to 16 hex digits. Normalize CRLF for
    /// cross-platform sources. A lone CR or Unicode line separator is distinct from a physical KatLang newline.
    /// </summary>
    private static string CorpusFingerprint(IEnumerable<FrontEndProgram> programs)
    {
        using var hash = IncrementalHash.CreateHash(HashAlgorithmName.SHA256);
        foreach (var program in programs)
            hash.AppendData(Encoding.UTF8.GetBytes($"{program.Id}\n{program.Source.Replace("\r\n", "\n", StringComparison.Ordinal)}\n\0"));
        return Convert.ToHexStringLower(hash.GetHashAndReset())[..16];
    }

    [Fact]
    public void CoverageFingerprint_PreservesSourceCharactersAcrossCheckouts()
    {
        var program = FrontEndDecisionCorpus.Programs[0];
        string Fingerprint(string separator) => CorpusFingerprint([program with { Source = $"a{separator}b" }]);
        var physicalLines = Fingerprint("\n");
        Assert.Equal(physicalLines, Fingerprint("\r\n"));
        Assert.NotEqual(physicalLines, Fingerprint("\r"));
        Assert.NotEqual(physicalLines, Fingerprint("\u2028"));
    }

    /// <summary>
    /// Every corpus with a measure below its baseline row, one line each: the kind of loss (see
    /// <see cref="CoverageRatchet_GuardedDecisionsCannotSilentlyShrink"/>), each measure that fell, and the observed row.
    /// </summary>
    private static List<string> CoverageShortfalls(IReadOnlyDictionary<string, CoverageRow> baseline, IReadOnlyDictionary<string, CoverageRow> observed)
    {
        var shortfalls = new List<string>();
        foreach (var (corpus, row) in baseline)
        {
            if (!observed.TryGetValue(corpus, out var now))
            {
                shortfalls.Add($"{corpus}: the corpus contributes no program; its baseline row is {row.ToSource()}");
                continue;
            }

            var fallen = CoverageMeasures.Where(measure => measure.Read(now) < measure.Read(row))
                .Select(measure => $"{measure.Name} {measure.Read(now)} < {measure.Read(row)}")
                .ToList();
            if (now.Programs < row.Programs)
                fallen.Insert(0, $"input programs {now.Programs} < {row.Programs}");
            if (fallen.Count == 0)
                continue;

            var kind = now.Fingerprint == row.Fingerprint
                ? "ACCIDENTAL LOSS: its ids and sources are the ones its baseline row counted, so the front end, a skip reason or " +
                  "the collector lost this coverage; fix that, or lower the row only for a reviewed reason recorded in the ledger"
                : $"CORPUS REVISION since its baseline row ({now.Programs} programs, {row.Programs} then): if the revision removes this " +
                  "coverage on purpose, replace the row with the observed one and record the change in the ledger; otherwise investigate the loss";
            shortfalls.Add($"{corpus}: {kind}. Below the baseline: {string.Join(", ", fallen)}. Observed row: {now.ToSource()}");
        }

        shortfalls.AddRange(observed.Keys.Where(corpus => !baseline.ContainsKey(corpus))
            .Select(corpus => $"{corpus}: no baseline row; add the observed row {observed[corpus].ToSource()}"));
        return shortfalls;
    }

    /// <summary>The measures whose sum over all corpora falls below the baseline's: all that a pooled floor sees.</summary>
    private static List<string> PooledShortfalls(IReadOnlyDictionary<string, CoverageRow> baseline, IReadOnlyDictionary<string, CoverageRow> observed)
        => CoverageMeasures
            .Where(measure => observed.Values.Sum(measure.Read) < baseline.Values.Sum(measure.Read))
            .Select(measure => $"{measure.Name} {observed.Values.Sum(measure.Read)} < {baseline.Values.Sum(measure.Read)}")
            .ToList();

    /// <summary>
    /// MANUALLY REVIEWED goldens of the collector, one per kind of decision. Everything else in the artifact is
    /// recorded from C# and checked by Lean; these are checked against the language rules by a reader, so a
    /// change to how a chain is rebuilt or a verdict is read shows here as a reviewed diff, not as a regenerated
    /// file. Each expected text is the block the artifact holds for that program, with the block prefix `p`.
    /// </summary>
    [Theory]
    [MemberData(nameof(ReviewedGoldens))]
    public void Collector_RendersTheReviewedGolden(string source, string expected)
    {
        var program = FrontEndDecisionCorpus.Collect("golden", "reviewed", source);

        Assert.Null(program.Skip);
        Assert.Equal(
            expected.ReplaceLineEndings("\n"),
            RenderProgram(program).Replace(PrefixPlaceholder, "p", StringComparison.Ordinal));
    }

    public static IEnumerable<object[]> ReviewedGoldens()
    {
        // A captured ancestor parameter beats a farther property: the prelude alias `pi` is the outermost level. `Inner`'s
        // `pi` is owned by an enclosing parameter, so promotion is not asked about it; `Outer`'s declarations meet its
        // parameter.
        yield return new object[]
        {
            "Outer(pi) = {\n    Inner = pi + 1\n    Inner\n}\nOuter(7)",
            """
            def p_0 : List OwnerLevel := { parameters := [], properties := ["Outer"] } :: prelude
            def p_1 : List OwnerLevel := { parameters := ["pi"], properties := ["Inner"] } :: p_0
            def p_2 : List OwnerLevel := { parameters := [], properties := [] } :: p_1
            #guard selectOwnedDeclaration p_2 "pi" == .parameter 1
            #guard elaboratesToParameter p_2 "pi" == true
            #guard selectOwnedDeclaration p_1 "Inner" == .property 0
            #guard elaboratesToParameter p_1 "Inner" == false
            #guard selectOwnedDeclaration p_0 "Outer" == .property 0
            #guard elaboratesToParameter p_0 "Outer" == false
            #guard promotes p_0 "Outer" == some false
            #guard ownedConflicts p_1 == []
            #guard validOwnedDeclarations p_2 == true

            """,
        };

        // A parameter-owned open head elaborates to a parameter read; the name it would have opened stays unowned. The
        // root's names resolve to its properties.
        yield return new object[]
        {
            "Lib = {\n    public X = 7\n}\nOther = {\n    public X = 8\n}\nF(Lib) = {\n    open Lib\n    X, Lib.X\n}\nF(Other)",
            """
            def p_0 : List OwnerLevel := { parameters := [], properties := ["Lib", "Other", "F"] } :: prelude
            def p_1 : List OwnerLevel := { parameters := [], properties := ["X"] } :: p_0
            def p_2 : List OwnerLevel := { parameters := [], properties := [] } :: p_1
            def p_3 : List OwnerLevel := { parameters := [], properties := ["X"] } :: p_0
            def p_4 : List OwnerLevel := { parameters := [], properties := [] } :: p_3
            def p_5 : List OwnerLevel := { parameters := ["Lib"], properties := [] } :: p_0
            #guard selectOwnedDeclaration p_5 "Lib" == .parameter 0 -- x2
            #guard openHead? (elaborateOpenHead p_5 "Lib") == some (true, "Lib")
            #guard selectOwnedDeclaration p_5 "X" == .none -- x2
            #guard elaboratesToParameter p_5 "X" == false -- x2
            #guard elaboratesToParameter p_5 "Lib" == true
            #guard selectOwnedDeclaration p_0 "F" == .property 0
            #guard elaboratesToParameter p_0 "F" == false
            #guard selectOwnedDeclaration p_0 "Other" == .property 0
            #guard elaboratesToParameter p_0 "Other" == false
            #guard promotes p_0 "F" == some false
            #guard promotes p_0 "Other" == some false

            """,
        };

        // The never-called root's inferred name is a parameter for a reference and owns no open head (the callable chain
        // `p_0c`). Its phantom signature meets only the root's own declarations; promotion over the root's opening chain is
        // not asked, as the front end rejects the program (the path `Lib.Sub` is not public).
        yield return new object[]
        {
            "open Lib.Sub\nLib = {\n    Sub = {\n        public Q(x) = x + 1\n    }\n}\nQ(5)",
            """
            def p_0 : List OwnerLevel := { parameters := ["Q"], properties := ["Lib"] } :: prelude
            def p_1 : List OwnerLevel := { parameters := [], properties := ["Sub"] } :: p_0
            def p_2 : List OwnerLevel := { parameters := [], properties := ["Q"] } :: p_1
            def p_3 : List OwnerLevel := { parameters := ["x"], properties := [] } :: p_2
            def p_0c : List OwnerLevel := { parameters := [], properties := ["Lib"] } :: prelude
            #guard selectOwnedDeclaration p_0c "Lib" == .property 0
            #guard openHead? (elaborateOpenHead p_0c "Lib") == some (false, "Lib")
            #guard selectOwnedDeclaration p_3 "x" == .parameter 0
            #guard elaboratesToParameter p_3 "x" == true
            #guard selectOwnedDeclaration p_0 "Q" == .parameter 0
            #guard elaboratesToParameter p_0 "Q" == true
            -- promotion at level 0 of "Q" omitted (the program has an invalid open target)
            #guard ownedConflicts p_0 == []

            """,
        };

        // A forwarded parameter is recorded apart from the name-resolution parameters, and its source is a forwarded
        // parameter; a builtin is a prelude property, so it resolves.
        yield return new object[]
        {
            "G = count + 0\nG((1, 2, 3))",
            """
            def p_0 : List OwnerLevel := { parameters := [], properties := ["G"] } :: prelude
            def p_1 : List OwnerLevel := { parameters := [], properties := [], forwarded := ["collection"] } :: p_0
            #guard selectOwnedDeclaration p_1 "count" == .property 2
            #guard elaboratesToParameter p_1 "count" == false
            #guard selectOwnedDeclaration p_0 "G" == .property 0
            #guard elaboratesToParameter p_0 "G" == false
            #guard promotes p_0 "G" == some false
            #guard promotes p_1 "count" == some false
            #guard forwardingSource p_1 true "collection" == .forwardedParameter

            """,
        };

        // A clause body's level owns its head's binders, and the family's lifting signature is the name its clauses agree
        // on.
        yield return new object[]
        {
            "F(0) = 1\nF(n) = 2\nF(1, 2)",
            """
            def p_0 : List OwnerLevel := { parameters := [], properties := ["F"] } :: prelude
            def p_1 : List OwnerLevel := { parameters := [], properties := [] } :: p_0
            def p_2 : List OwnerLevel := { parameters := ["n"], properties := [] } :: p_0
            #guard selectOwnedDeclaration p_0 "F" == .property 0
            #guard elaboratesToParameter p_0 "F" == false
            #guard promotes p_0 "F" == some false
            #guard familyLiftingSignature? [clause (.litInt 0), clause (.bind "n")] == some [.capture { name := "n" }] -- family F

            """,
        };

        // A level whose chain writes an `open` asks promotion over the encoded pre-exposure tree, at its property path: `X`
        // resolves through the open, `y` is promoted.
        yield return new object[]
        {
            "Lib = {\n    public X = 7\n}\nF = {\n    open Lib\n    X + y\n}\nF(1)",
            """
            def p_0 : List OwnerLevel := { parameters := [], properties := ["Lib", "F"] } :: prelude
            def p_1 : List OwnerLevel := { parameters := [], properties := ["X"] } :: p_0
            def p_2 : List OwnerLevel := { parameters := [], properties := [] } :: p_1
            def p_3 : List OwnerLevel := { parameters := ["y"], properties := [] } :: p_0
            def p_tree : Expr :=
              .algorithmExpr (alg [] [] [privateProp "Lib" (alg [] [] [publicProp "X" (alg [] [] [] [.num 7])] []), privateProp "F" (alg ["y"] [.resolve "Lib"] [] [(.binary .add (.resolve "X") (.param "y"))])] [(.call (.resolve "F") [.num 1])])
            def p_s3 : Option (Algorithm × EvalCtx) := treeSite p_tree [.property "F"]
            #guard selectOwnedDeclaration p_3 "Lib" == .property 1
            #guard openHead? (elaborateOpenHead p_3 "Lib") == some (false, "Lib")
            #guard selectOwnedDeclaration p_3 "X" == .none
            #guard elaboratesToParameter p_3 "X" == false
            #guard selectOwnedDeclaration p_3 "y" == .parameter 0
            #guard elaboratesToParameter p_3 "y" == true
            #guard selectOwnedDeclaration p_0 "F" == .property 0
            #guard elaboratesToParameter p_0 "F" == false
            #guard promotes p_0 "F" == some false
            #guard promotesIn p_s3 "X" == some false
            #guard promotesIn p_s3 "y" == some true

            """,
        };

        // Forwarding sources: `B` receives a forwarded `y`, the closed `C(y)` reuses its own `y`, `G` reuses the `y` of the
        // enclosing `F(y)`. `H`'s property `x` collides with its parameter `x`, which makes the chain of `x`'s body
        // invalid.
        yield return new object[]
        {
            "A = y + 1\nB = A * 2\nC(y) = A * 3\nF(y) = {\n    G = A * 10\n    G\n}\nH(x) = {\n    x = 1\n    x + 2\n}\nB(1) + C(2) + F(3) + H(4)",
            """
            def p_0 : List OwnerLevel := { parameters := [], properties := ["A", "B", "C", "F", "H"] } :: prelude
            def p_1 : List OwnerLevel := { parameters := ["y"], properties := [] } :: p_0
            def p_2 : List OwnerLevel := { parameters := [], properties := [], forwarded := ["y"] } :: p_0
            def p_3 : List OwnerLevel := { parameters := ["y"], properties := [] } :: p_0
            def p_4 : List OwnerLevel := { parameters := ["y"], properties := ["G"] } :: p_0
            def p_5 : List OwnerLevel := { parameters := [], properties := [] } :: p_4
            def p_6 : List OwnerLevel := { parameters := ["x"], properties := ["x"] } :: p_0
            def p_7 : List OwnerLevel := { parameters := [], properties := [] } :: p_6
            #guard selectOwnedDeclaration p_1 "y" == .parameter 0
            #guard elaboratesToParameter p_1 "y" == true
            #guard selectOwnedDeclaration p_2 "A" == .property 1
            #guard elaboratesToParameter p_2 "A" == false
            #guard selectOwnedDeclaration p_3 "A" == .property 1
            #guard elaboratesToParameter p_3 "A" == false
            #guard selectOwnedDeclaration p_5 "A" == .property 2
            #guard elaboratesToParameter p_5 "A" == false
            #guard selectOwnedDeclaration p_4 "G" == .property 0
            #guard elaboratesToParameter p_4 "G" == false
            #guard selectOwnedDeclaration p_6 "x" == .parameter 0
            #guard elaboratesToParameter p_6 "x" == true
            #guard selectOwnedDeclaration p_0 "B" == .property 0
            #guard elaboratesToParameter p_0 "B" == false
            #guard selectOwnedDeclaration p_0 "C" == .property 0
            #guard elaboratesToParameter p_0 "C" == false
            #guard selectOwnedDeclaration p_0 "F" == .property 0
            #guard elaboratesToParameter p_0 "F" == false
            #guard selectOwnedDeclaration p_0 "H" == .property 0
            #guard elaboratesToParameter p_0 "H" == false
            #guard promotes p_0 "B" == some false
            #guard promotes p_0 "C" == some false
            #guard promotes p_0 "F" == some false
            #guard promotes p_0 "H" == some false
            #guard promotes p_1 "y" == some true
            #guard promotes p_2 "A" == some false
            #guard forwardingSource p_2 true "y" == .forwardedParameter
            #guard forwardingSource p_3 false "y" == .ownParameter
            #guard promotes p_5 "A" == some false
            #guard forwardingSource p_5 true "y" == .capturedParameter 1
            #guard ownedConflicts p_4 == []
            #guard ownedConflicts p_6 == ["x"]
            #guard validOwnedDeclarations p_5 == true
            #guard validOwnedDeclarations p_7 == false

            """,
        };

        // The root's phantom `Q` is checked against the root's own declarations only: `F`'s property `Q` meets `F`'s
        // parameter over the CALLABLE chain `p_3c`, where it does not collide (over `p_3` it would collide with the
        // phantom).
        yield return new object[]
        {
            "Lib = {\n    public Q = 1\n}\nF(x) = {\n    Q = x\n    Q\n}\nQ + F(1)",
            """
            def p_0 : List OwnerLevel := { parameters := ["Q"], properties := ["Lib", "F"] } :: prelude
            def p_1 : List OwnerLevel := { parameters := [], properties := ["Q"] } :: p_0
            def p_2 : List OwnerLevel := { parameters := [], properties := [] } :: p_1
            def p_3 : List OwnerLevel := { parameters := ["x"], properties := ["Q"] } :: p_0
            def p_4 : List OwnerLevel := { parameters := [], properties := [] } :: p_3
            def p_0c : List OwnerLevel := { parameters := [], properties := ["Lib", "F"] } :: prelude
            def p_3c : List OwnerLevel := { parameters := ["x"], properties := ["Q"] } :: p_0c
            def p_4c : List OwnerLevel := { parameters := [], properties := [] } :: p_3c
            #guard selectOwnedDeclaration p_4 "x" == .parameter 1
            #guard elaboratesToParameter p_4 "x" == true
            #guard selectOwnedDeclaration p_3 "Q" == .property 0
            #guard elaboratesToParameter p_3 "Q" == false
            #guard selectOwnedDeclaration p_0 "Q" == .parameter 0
            #guard elaboratesToParameter p_0 "Q" == true
            #guard selectOwnedDeclaration p_0 "F" == .property 0
            #guard elaboratesToParameter p_0 "F" == false
            #guard promotes p_0 "Q" == some true
            #guard promotes p_0 "F" == some false
            #guard ownedConflicts p_0 == []
            #guard ownedConflicts p_3c == []
            #guard validOwnedDeclarations p_4c == true

            """,
        };

        // A slot role the output shows: `Inc` fills position 1 of the clause family `Pick`, a VALUE slot, so it is lifted
        // and `Use` receives a forwarded `x`. The family's lifting signature names its positions `n` and `v`.
        yield return new object[]
        {
            "Inc(x) = x + 1\nPick(0, v) = 0\nPick(n, v) = v\nUse = Pick(1, Inc)\nUse(4)",
            """
            def p_0 : List OwnerLevel := { parameters := [], properties := ["Use", "Inc", "Pick"] } :: prelude
            def p_1 : List OwnerLevel := { parameters := [], properties := [], forwarded := ["x"] } :: p_0
            def p_2 : List OwnerLevel := { parameters := ["x"], properties := [] } :: p_0
            def p_3 : List OwnerLevel := { parameters := ["v"], properties := [] } :: p_0
            def p_4 : List OwnerLevel := { parameters := ["n", "v"], properties := [] } :: p_0
            #guard selectOwnedDeclaration p_1 "Pick" == .property 1
            #guard elaboratesToParameter p_1 "Pick" == false
            #guard selectOwnedDeclaration p_1 "Inc" == .property 1
            #guard elaboratesToParameter p_1 "Inc" == false
            #guard selectOwnedDeclaration p_2 "x" == .parameter 0
            #guard elaboratesToParameter p_2 "x" == true
            #guard selectOwnedDeclaration p_4 "v" == .parameter 0
            #guard elaboratesToParameter p_4 "v" == true
            #guard selectOwnedDeclaration p_0 "Use" == .property 0
            #guard elaboratesToParameter p_0 "Use" == false
            #guard promotes p_0 "Use" == some false
            #guard promotes p_1 "Pick" == some false
            #guard promotes p_1 "Inc" == some false
            #guard forwardingSource p_1 true "x" == .forwardedParameter
            #guard liftingSlotRole .family 1 true == .value -- Pick: Inc
            #guard familyLiftingSignature? [clause (.sequenceValue [.litInt 0, .bind "v"]), clause (.sequenceValue [.bind "n", .bind "v"])] == some [.capture { name := "n" }, .capture { name := "v" }] -- family Pick

            """,
        };

        // A refused forward that names one binding: the closed `Use(x)` binds `x`, so of the two names `Scale` requests
        // only `k` is unavailable.
        yield return new object[]
        {
            "Scale(x, k) = x * k\nUse(x) = Scale + 0\nUse(3)",
            """
            def p_0 : List OwnerLevel := { parameters := [], properties := ["Scale", "Use"] } :: prelude
            def p_1 : List OwnerLevel := { parameters := ["x", "k"], properties := [] } :: p_0
            def p_2 : List OwnerLevel := { parameters := ["x"], properties := [] } :: p_0
            #guard selectOwnedDeclaration p_1 "x" == .parameter 0
            #guard elaboratesToParameter p_1 "x" == true
            #guard selectOwnedDeclaration p_1 "k" == .parameter 0
            #guard elaboratesToParameter p_1 "k" == true
            #guard selectOwnedDeclaration p_2 "Scale" == .property 1
            #guard elaboratesToParameter p_2 "Scale" == false
            #guard selectOwnedDeclaration p_0 "Use" == .property 0
            #guard elaboratesToParameter p_0 "Use" == false
            #guard promotes p_0 "Use" == some false
            #guard forwardingSource p_2 false "k" == .unavailable

            """,
        };

        // The same operand where `Use(p)` binds neither name: one bare reference, two unbound names, no guard.
        yield return new object[]
        {
            "Scale(x, k) = x * k\nUse(p) = Scale + 0\nUse(3)",
            """
            def p_0 : List OwnerLevel := { parameters := [], properties := ["Scale", "Use"] } :: prelude
            def p_1 : List OwnerLevel := { parameters := ["x", "k"], properties := [] } :: p_0
            def p_2 : List OwnerLevel := { parameters := ["p"], properties := [] } :: p_0
            #guard selectOwnedDeclaration p_1 "x" == .parameter 0
            #guard elaboratesToParameter p_1 "x" == true
            #guard selectOwnedDeclaration p_1 "k" == .parameter 0
            #guard elaboratesToParameter p_1 "k" == true
            #guard selectOwnedDeclaration p_2 "Scale" == .property 1
            #guard elaboratesToParameter p_2 "Scale" == false
            #guard selectOwnedDeclaration p_0 "Use" == .property 0
            #guard elaboratesToParameter p_0 "Use" == false
            #guard promotes p_0 "Use" == some false
            -- 1 refused forward(s) not attributed: 2 unbound names share the bare reference(s)

            """,
        };

        // Bare forwarding reports each parameter it cannot supply: `Use(p) = Mix` supplies `p` and refuses `q` and `r`.
        yield return new object[]
        {
            "Mix(p, q, r) = p + q + r\nUse(p) = Mix\nUse(1)",
            """
            def p_0 : List OwnerLevel := { parameters := [], properties := ["Mix", "Use"] } :: prelude
            def p_1 : List OwnerLevel := { parameters := ["p", "q", "r"], properties := [] } :: p_0
            def p_2 : List OwnerLevel := { parameters := ["p"], properties := [] } :: p_0
            #guard selectOwnedDeclaration p_1 "p" == .parameter 0
            #guard elaboratesToParameter p_1 "p" == true
            #guard selectOwnedDeclaration p_1 "q" == .parameter 0
            #guard elaboratesToParameter p_1 "q" == true
            #guard selectOwnedDeclaration p_1 "r" == .parameter 0
            #guard elaboratesToParameter p_1 "r" == true
            #guard selectOwnedDeclaration p_2 "Mix" == .property 1
            #guard elaboratesToParameter p_2 "Mix" == false
            #guard selectOwnedDeclaration p_0 "Use" == .property 0
            #guard elaboratesToParameter p_0 "Use" == false
            #guard promotes p_0 "Use" == some false
            #guard forwardingSource p_2 false "q" == .unavailable
            #guard forwardingSource p_2 false "r" == .unavailable

            """,
        };

        // The grouped collector beside an enclosing binding (formerly FD-F2): the callee's `xs` is selected by name, so
        // the one read is `Outer`'s parameter, one level out. `Use`'s own collector `items` is not read at all — the
        // removed by-shape supply emitted it as an `.ownParameter` read here.
        yield return new object[]
        {
            "Get([*xs]) = xs.count\nOuter(*xs) = {\n    Use(*items) = [Get][0]\n    Use(3, 4)\n}\nOuter(1, 2, 3)",
            """
            def p_0 : List OwnerLevel := { parameters := [], properties := ["Get", "Outer"] } :: prelude
            def p_1 : List OwnerLevel := { parameters := ["xs"], properties := [] } :: p_0
            def p_2 : List OwnerLevel := { parameters := ["xs"], properties := ["Use"] } :: p_0
            def p_3 : List OwnerLevel := { parameters := ["items"], properties := [] } :: p_2
            #guard selectOwnedDeclaration p_1 "xs" == .parameter 0
            #guard elaboratesToParameter p_1 "xs" == true
            #guard selectOwnedDeclaration p_1 "count" == .property 2
            #guard elaboratesToParameter p_1 "count" == false
            #guard selectOwnedDeclaration p_3 "Get" == .property 2
            #guard elaboratesToParameter p_3 "Get" == false
            #guard selectOwnedDeclaration p_2 "Use" == .property 0
            #guard elaboratesToParameter p_2 "Use" == false
            #guard selectOwnedDeclaration p_0 "Outer" == .property 0
            #guard elaboratesToParameter p_0 "Outer" == false
            #guard promotes p_0 "Outer" == some false
            #guard forwardingSource p_3 false "xs" == .capturedParameter 1
            #guard ownedConflicts p_2 == []
            #guard validOwnedDeclarations p_3 == true

            """,
        };

    }

    private sealed record Totals(
        int Programs,
        int NameOccurrences,
        int ParameterVerdicts,
        int DotFallbacks,
        int OpenHeads,
        int ParameterOpenHeads,
        int Families,
        int UnnameableFamilies,
        int SkippedFamilies,
        int Levels,
        int ForwardedLevels,
        int FinalTreeConfirmed,
        int FinalTreeNoSpan,
        int FinalTreeNoCounterpart,
        int InferringLevels,
        int PromotionsOverChain,
        int PromotionsOverTree,
        int PromotedNames,
        int ResolvedNames,
        int ResolvedThroughOpen,
        int NotAskedEnclosingParameter,
        int NotAskedNotParticipating,
        int NotAskedPreludeOnly,
        int GuardedAmbiguousOpen,
        int UnguardedRejected,
        int UnguardedUnspellable,
        int UnguardedNoPath,
        int TreePrograms,
        int ForwardingOwn,
        int ForwardingCaptured,
        int ForwardingForwarded,
        int ForwardingUnavailable,
        int AttributedLifts,
        int UnattributedLifts,
        int CollisionLevels,
        int ConflictingLevels,
        int ConflictingNames,
        int ValidityChains,
        int InvalidChains,
        int UnavailableFromBareForwarding,
        int BareRefusalsOfForm,
        int MultiNameRefusals,
        int MultiNameRefusalNames,
        int WrittenCalls,
        int WrittenPositions,
        int ReceiverOutsideSupply,
        int ShownValue,
        int ReportedValue,
        int ShownCallable,
        int RefusedOrCallable,
        int NoRoleSensitiveReference,
        int CalleeNotRead,
        int PositionNotRead,
        int SynthesizedCallSlots,
        int NoFinalCounterpartSlots,
        int RoleProgramsShown,
        int ControlPrograms,
        int ControlProbes,
        int ControlRefused)
    {
        public static Totals Of(IEnumerable<FrontEndProgram> programs)
        {
            var guarded = programs.Where(static program => program.Skip is null).ToList();
            var occurrences = guarded.SelectMany(static program => program.Occurrences).ToList();
            var names = occurrences.Where(static occurrence => occurrence.Site != FrontEndSite.OpenHead).ToList();
            var heads = occurrences.Where(static occurrence => occurrence.Site == FrontEndSite.OpenHead).ToList();
            var families = guarded.SelectMany(static program => program.Families).ToList();
            var levels = guarded.SelectMany(static program => program.Levels.Select(level => (Program: program, Level: level))).ToList();
            var promotions = levels
                .SelectMany(static pair => pair.Level.Promotions.Select(promotion => (pair.Program, pair.Level, Promotion: promotion)))
                .ToList();
            var asked = promotions.Where(static entry => entry.Promotion.IsAsked).ToList();
            var forwardings = levels.SelectMany(static pair => pair.Level.Forwardings).ToList();
            int Class(FrontEndPromotionClass promotionClass) => promotions.Count(entry => entry.Promotion.Class == promotionClass);
            int Slots(FrontEndSlotOutcome outcome) => guarded.Sum(program => program.SlotOutcomes.GetValueOrDefault(outcome));
            var bareRefusals = guarded.SelectMany(static program => program.BareRefusals).ToList();
            return new(
                guarded.Count,
                names.Count,
                names.Count(static occurrence => occurrence.IsParameter),
                names.Count(static occurrence => occurrence.Site == FrontEndSite.DotFallback),
                heads.Count,
                heads.Count(static occurrence => occurrence.IsParameter),
                families.Count(static family => family.SkipReason is null),
                families.Count(static family => family.SkipReason is null && family.Expected == "none"),
                families.Count(static family => family.SkipReason is not null),
                guarded.Sum(static program => program.Levels.Count),
                guarded.Sum(static program => program.Levels.Count(static level => level.Forwarded.Count > 0)),
                guarded.Sum(static program => program.FinalTree.Confirmed),
                guarded.Sum(static program => program.FinalTree.NoSpan),
                guarded.Sum(static program => program.FinalTree.NoCounterpart),
                levels.Count(static pair => pair.Level.Infers),
                asked.Count(static entry => PromotionSite(entry.Program, entry.Level) == SiteKind.Chain),
                asked.Count(static entry => PromotionSite(entry.Program, entry.Level) == SiteKind.Tree),
                asked.Count(static entry => entry.Promotion.Class == FrontEndPromotionClass.Promoted && PromotionSite(entry.Program, entry.Level) != SiteKind.None),
                asked.Count(static entry => entry.Promotion.Class == FrontEndPromotionClass.Resolves && PromotionSite(entry.Program, entry.Level) != SiteKind.None),
                asked.Count(static entry => entry.Promotion.Class == FrontEndPromotionClass.Resolves && entry.Promotion.ThroughOpen && PromotionSite(entry.Program, entry.Level) != SiteKind.None),
                Class(FrontEndPromotionClass.EnclosingParameter),
                Class(FrontEndPromotionClass.NotParticipating),
                Class(FrontEndPromotionClass.PreludeOnly),
                asked.Count(static entry => entry.Promotion.Class == FrontEndPromotionClass.AmbiguousOpen && PromotionSite(entry.Program, entry.Level) != SiteKind.None),
                asked.Count(static entry => PromotionSite(entry.Program, entry.Level) == SiteKind.None && entry.Program.TreeSkipReason == FrontEndDecisionCorpus.InvalidOpenTarget),
                asked.Count(static entry => PromotionSite(entry.Program, entry.Level) == SiteKind.None && entry.Program.TreeSkipReason == FrontEndDecisionCorpus.UnspellableLiteral),
                asked.Count(static entry => PromotionSite(entry.Program, entry.Level) == SiteKind.None && entry.Program.TreeSkipReason is null),
                guarded.Count(static program => program.Tree is not null),
                forwardings.Count(static forwarding => forwarding.Kind == FrontEndForwardingKind.Own),
                forwardings.Count(static forwarding => forwarding.Kind == FrontEndForwardingKind.Captured),
                forwardings.Count(static forwarding => forwarding.Kind == FrontEndForwardingKind.Forwarded),
                forwardings.Count(static forwarding => forwarding.Kind == FrontEndForwardingKind.Unavailable),
                guarded.Sum(static program => program.Lifts.Attributed),
                guarded.Sum(static program => program.Lifts.Unattributed),
                levels.Count(static pair => GuardsCollisions(pair.Level)),
                levels.Count(static pair => pair.Level.Conflicts.Count > 0),
                levels.Sum(static pair => pair.Level.Conflicts.Count),
                levels.Count(static pair => GuardsValidity(pair.Level)),
                levels.Count(static pair => GuardsValidity(pair.Level) && !ValidityExpected(pair.Level)),
                bareRefusals.Sum(static refusal => refusal.Attributed.Count),
                bareRefusals.Sum(static refusal => refusal.Reports - refusal.Attributed.Count),
                guarded.Sum(static program => program.Lifts.MultiNameRefusals),
                guarded.Sum(static program => program.Lifts.MultiNameRefusalNames),
                guarded.Sum(static program => program.WrittenCalls),
                guarded.Sum(static program => program.WrittenPositions),
                Slots(FrontEndSlotOutcome.ReceiverOutsideSupply),
                Slots(FrontEndSlotOutcome.ShownValue) + Slots(FrontEndSlotOutcome.ReportedValue),
                Slots(FrontEndSlotOutcome.ReportedValue),
                Slots(FrontEndSlotOutcome.ShownCallable),
                Slots(FrontEndSlotOutcome.RefusedOrCallable),
                Slots(FrontEndSlotOutcome.NoRoleSensitiveReference),
                Slots(FrontEndSlotOutcome.CalleeNotRead),
                Slots(FrontEndSlotOutcome.PositionNotRead),
                Slots(FrontEndSlotOutcome.SynthesizedCall),
                Slots(FrontEndSlotOutcome.NoFinalCounterpart),
                guarded.Count(static program => program.SlotRoles.Count > 0),
                guarded.Count(static program => ExposureControlProbes(program).Any()),
                guarded.Sum(static program => ExposureControlProbes(program).Count()),
                guarded.Sum(static program => ExposureControlProbes(program).Count(entry => IsExposureSensitive(program, entry.Level, entry.Promotion.Name))));
        }
    }

    internal static string GenerateArtifact() => GenerateArtifact(FrontEndDecisionCorpus.Programs);

    /// <summary>
    /// The artifact over <paramref name="programs"/>: the corpus programs, or a variant of them a test builds to show what
    /// the generator would emit for it.
    /// </summary>
    private static string GenerateArtifact(IReadOnlyList<FrontEndProgram> programs)
    {
        var totals = Totals.Of(programs);
        var grouping = ClauseGroupingDifferential.Comparisons;
        var corpusGrouping = ClauseGroupingDifferential.Corpus;
        var corpusGroups = corpusGrouping.Comparisons;
        var skipped = programs.Where(static program => program.Skip is not null).ToList();
        string CorpusCount(string corpus) => $"{programs.Count(program => program.Corpus == corpus)}";

        // Programs whose levels and decisions are identical (the explorer corpus is templates x values, and a
        // template's names rarely depend on the value) share ONE block, in first-occurrence order. Nothing is
        // sampled: a block is the exact text every member program renders to.
        var blocks = new List<(string Body, List<FrontEndProgram> Members)>();
        var blockOf = new Dictionary<string, int>(StringComparer.Ordinal);
        foreach (var program in programs.Where(static program => program.Skip is null))
        {
            var body = RenderProgram(program);
            if (blockOf.TryGetValue(body, out var known))
            {
                blocks[known].Members.Add(program);
            }
            else
            {
                blockOf.Add(body, blocks.Count);
                blocks.Add((body, [program]));
            }
        }

        var builder = new StringBuilder();
        builder.Append($"""
            import KatLang

            /-!
            GENERATED FILE - DO NOT EDIT BY HAND.

            Front-end decision differential: the Lean front-end specification functions of `lean/KatLang.lean`
            against the decisions the C# front end made on every program of four corpora: the semantic explorer
            (dotnet/tests/KatLang.Tests/SemanticExplorerCorpus.cs), the language specification
            (conformance/cases.json), the SEM-2B generated corpus
            (dotnet/fuzz/KatLang.ParserFuzz/Semantic/SemanticCorpus.cs, every base, alpha-rename and declaration-reorder source with
            `trace(x) = x` and `wait(x) = x` prepended, as lean/CoreTests/SemanticGeneratedCases.lean encodes it) and
            the tutorial's source fences (tutorial.md, by ordinal); and on the front-end witnesses
            (dotnet/tests/KatLang.Tests/FrontEndWitnesses.cs), each a base program with its alpha-rename and its
            declaration-reorder, the two SEM-2B transformations. Lean has no front end: the other generated
            corpora evaluate a tree C# already elaborated, so they take these decisions as INPUT. Here each
            decision is an expectation.

            What is compared (generator: dotnet/tests/KatLang.Tests/FrontEndDecisionCorpus.cs):
            - `selectOwnedDeclaration` — C#'s owned-binding fact for the name in its scope (parameter or
              property, with the deciding level's position in the chain; the fact parameter detection's rewrite
              and `ElaboratedScopeLookup.SelectOwnedDeclaration` read);
            - `elaboratesToParameter` — the node parameter detection left for the occurrence (`Expr.Param` or
              `Expr.Resolve`), which the complete pipeline's tree was checked to keep for every written name
              it still holds;
            - `elaborateOpenHead` — the node detection left as the head of each static `open` target, over the
              chain of CALLABLE bindings (the never-called program root's phantom signature omitted: chains `_c`);
            - `familyLiftingSignature?` — `ImplicitArgumentResolver.DeriveFamilyLiftingSignature` on each clause
              family's heads;
            - `Algorithm.elaborateClauseGroup` (clause grouping, Q-35) — on every clause group of the clause-grouping
              witnesses (dotnet/tests/KatLang.Tests/ClauseGroupingDifferential.cs; each a complete program, its source
              below) and of every LanguageSpec program the parser accepts: the group's ordered pre-grouping clauses, each
              written head with its parsed body, recorded at the parser's own call to `Algorithm.ElaborateClauseGroup`
              together with what that call returned. Lean's helper is applied to the encoded clauses, and `groupsAs`
              requires the result C# returned, compared whole through the total structural printer: ordinary or family,
              the installed parameter patterns, every open list (the family's own and each branch body's), the bodies'
              properties and rows, and the branches in order. Where a family's first clause writes an `open` beside a
              sibling that writes none, `exposesFirstBranchOpenLeak` checks that the historical X-10 shape (the family
              also owning that open) fails the comparison from either side. LanguageSpec groups whose clauses and result
              print identically share one guard that names every one of them. Outside the comparison: what the encoder
              does not print (spans, C#'s written-list flag, a recovered head), how the parser forms a group (membership,
              order, visibility, output-spreading marker, diagnostics), the groups of a program the parser rejects, and
              inputs with no Lean spelling (a META binder, a recovery placeholder, a literal the core cannot spell, a body
              that still holds a Grace marker; the LanguageSpec ones are counted by reason in the partition);
            - `shouldTreatAsImplicitParam` (promotion) — for each candidate name of an inferring level (a name its
              rows write), the detection operation's `IsInput` verdict: `some true` for an inferred input, `some false`
              for a resolved declaration and `ambiguousAt` for the matching ambiguous lookup error. Asked as
              `promotes chain name` over a lookup site built from the owner chain when no level of the chain writes
              an `open` (each level an algorithm declaring its property names, wired under Lean's `preludeAlg`), and as
              `promotesIn site name` over the ENCODED resolved tree before exposure classification when one does (`treeSite`: the root
              wired as `runResultM` wires it, then each property or branch body on the level's path), since open resolution
              needs the real providers. Not asked, as Lean's probe is not that decision: a name an established
              parameter binding owns (the caller excludes it; FD-1 checks the binding), a free name no reading of
              which participates (a dot fallback no receiver can select, the OD-B path whose receiver is known only at
              run time: rooted at a parameter or reaching a runtime-target alias), a C#
              prelude member Lean's prelude does not model (`Math` members, `load`; Lean's prelude is pinned below);
              and, over an encoded tree only, a program with an invalid open target or an unsupported literal or anonymous block address.
              Promotion is decided at DETECTION, on declarations no pass has classified yet: an encoded tree holds every
              property as written (no local-only exposure), so a member or provider the complete pipeline later makes
              local-only is found here as C# found it. THE FD-P1 CONTROL: where the complete pipeline's tree, after exposure
              classification, prints differently (`_classified`), every probe over the tree is asked over that tree too
              (`afterExposureAt`, sites `_c`) and must answer as it did at detection, or, for each probe
              `Promotion_FindsDeclarationsBeforeExposureClassifiesThem` pins as exposure-sensitive, be refused there as a
              local-only read: the probes a generator that took that tree would get wrong;
            - `forwardingSource` — each requested capture of a lifted call against the corresponding synthesized
              argument, in order (including repeated names). The entire set of lifts agrees with the resolver's
              synthesis counter. An argument reads a parameter added to this level, one it already owned or the
              nearest enclosing binding. A REFUSED forward is `.unavailable` where the refusal names one binding: a
              closed value operand that stays bare although its callee requires supplied arguments, when exactly one
              requested name has no parameter binding there; and a closed lone row whose bare forwarding reported
              `UnforwardableParameter` naming an unbound fixed capture, including a report beside a pattern mismatch. A bare
              reference whose callee leaves two or more names unbound is ONE observation for all of them and is
              not attributed, and a bare-forwarding refusal of a pattern's FORM is `bareForwardingArgument`'s
              decision, not this function's: both are counted and left as comments.
              EVERY INPUT IS SELECTED BY ITS BINDING NAME (PAR-07; KatLang.lean, "Implicit argument resolution"): the
              names a lifted call reads are exactly the names its callee requests, in order, so every guard here asks
              this function about the callee's own name. The generator refuses a lifted call that reads any other
              binding, so the by-shape supply removed on 2026-12-16 — a caller's lone top-level collector read for a
              callee's differently named grouped collector, the ledger's FD-F1 and FD-F2 — cannot be emitted: where it
              applied, a closed body now shows `.unavailable` for the callee's name, or `.capturedParameter` where an
              enclosing parameter binds it;
            - `conflictingOwnedNames` (as `ownedConflicts chain`) — the properties of each declaring level the
              complete pipeline's `ParameterPropertyCollisionValidator` reported, located by declaration span. The
              root's phantom signature is checked against the root's own declarations only (chain `p_0`), and every
              nested level against the callable chain, as that validator does; `validOwnedDeclarations` over the
              same chain of every innermost level;
            - `liftingSlotRole` — `FormulaLiftingRoles.SlotRole` on every callee kind, positions 0..{RolePositions - 1},
              with and without a known position: the whole table. And PER WRITTEN CALL, at every supplied slot whose
              role the pipeline's OUTPUT shows. A diagnostic of kind UnliftableClauseFamily at the slot's own reference
              identifies a value role. The tree alone shows the decision where a slot holds a bare reference whose
              callee has a nameable lifting signature that requires supplied arguments: in a VALUE role it is the
              synthesized call the complete tree holds there, and in a CALLABLE role it stays as written although
              nothing could have refused its lift (an inferring body, or a closed one that binds every requested
              name). The callee's KIND is read from its Q3 invocation endpoint, never from the resolver's private
              classification, and its row of C#'s table must give the role shown, or generation throws; a selected
              fallback `R.F(args)` is the call `F(R, args)`, and an edge the runtime decides gives its arguments a
              dynamic callee. Every other slot shows no role (the partition says why): the kinds `user` and `dynamic`
              give one row and cannot be told apart by any output, nor can `family` and `strictValue`.

            Each chain is rebuilt from the DETECTED tree's nesting (a body's stored parameter patterns and
            property names, a clause body's head binders), innermost level first, ending in the prelude's
            property level. `forwarded` lists the parameters automatic forwarding added afterwards (the resolved
            signature minus the detected one); the owner walk never reads it. Identical guards of one program
            are emitted once, with their multiplicity, and programs whose levels and guards are identical share
            one block that names every one of them ({blocks.Count} blocks): nothing is sampled.

            Partition:
            - corpus programs: {programs.Count} (explorer {CorpusCount(FrontEndDecisionCorpus.ExplorerCorpus)}, spec {CorpusCount(FrontEndDecisionCorpus.LanguageSpecCorpus)}, SEM-2B {CorpusCount(FrontEndDecisionCorpus.SemanticGeneratedCorpus)}, tutorial {CorpusCount(FrontEndDecisionCorpus.TutorialCorpusName)},
              witness {CorpusCount(FrontEndDecisionCorpus.WitnessCorpus)}: {FrontEndWitnesses.All.Count} witnesses, three members each)
            - skipped, the parser rejected the source: {skipped.Count(static program => program.Skip == FrontEndSkip.SyntaxError)}
            - skipped, an unresolved `load` directive (module elaboration is async-only): {skipped.Count(static program => program.Skip == FrontEndSkip.UnresolvedLoad)}
            - skipped, parameter inference refused as circular: {skipped.Count(static program => program.Skip == FrontEndSkip.UndecidedInference)}
            - excluded by exact id, a reviewed Lean/C# disagreement (class and witness in
              `FrontEndDecisionCorpus.ReviewedDriftById`): {skipped.Count(static program => program.Skip == FrontEndSkip.ReviewedDrift)}
            - guarded programs: {totals.Programs} ({totals.Levels} scope levels, {totals.ForwardedLevels} with a forwarded parameter)
            - name occurrences: {totals.NameOccurrences} ({totals.ParameterVerdicts} parameters, {totals.DotFallbacks} dot-edge fallback names)
            - of those names and heads, the same node in the complete pipeline's tree (matched by source span):
              {totals.FinalTreeConfirmed}; with no source span to match by (names the parser synthesized, such as the plumbing of an
              assignment deconstruction): {totals.FinalTreeNoSpan}; with no node of that span and name left there: {totals.FinalTreeNoCounterpart}
            - open heads: {totals.OpenHeads} ({totals.ParameterOpenHeads} parameter-owned)
            - clause families: {totals.Families} ({totals.UnnameableFamilies} with no lifting signature); skipped, a head with no Lean spelling: {totals.SkippedFamilies}
            - promotion: {totals.InferringLevels} inferring levels; {totals.PromotionsOverChain + totals.PromotionsOverTree} decisions guarded ({totals.PromotionsOverChain} over an owner chain, {totals.PromotionsOverTree} over an encoded tree
              of {totals.TreePrograms} programs): {totals.PromotedNames} promoted, {totals.ResolvedNames} resolved ({totals.ResolvedThroughOpen} through an open), {totals.GuardedAmbiguousOpen} ambiguous; not asked: {totals.NotAskedEnclosingParameter} owned
              by an enclosing parameter, {totals.NotAskedNotParticipating} not participating, {totals.NotAskedPreludeOnly} a C#-only prelude member;
              not guarded over an encoded tree: {totals.UnguardedRejected} in a program with an invalid open, {totals.UnguardedUnspellable} in a program the encoder cannot spell, {totals.UnguardedNoPath} with no property path
            - FD-P1 control: {totals.ControlPrograms} of those {totals.TreePrograms} programs have a tree that prints differently after exposure classification;
              their {totals.ControlProbes} probes over it: {totals.ControlRefused} refused as a local-only read (pinned as exposure-sensitive), {totals.ControlProbes - totals.ControlRefused} answer as at detection
            - forwarding: {totals.ForwardingOwn + totals.ForwardingCaptured + totals.ForwardingForwarded} reads ({totals.ForwardingOwn} own, {totals.ForwardingCaptured} captured, {totals.ForwardingForwarded} forwarded) in {totals.AttributedLifts} lifted calls;
              every read under the name its callee requests; unattributed lifts: {totals.UnattributedLifts}
            - refused forwards: {totals.ForwardingUnavailable} unavailable sources ({totals.ForwardingUnavailable - totals.UnavailableFromBareForwarding} at closed value operands, {totals.UnavailableFromBareForwarding} from bare-forwarding reports);
              not attributed: {totals.MultiNameRefusals} bare references whose callee leaves {totals.MultiNameRefusalNames} names unbound between them,
              {totals.BareRefusalsOfForm} bare-forwarding refusals of a pattern's form
            - slot roles: {totals.WrittenCalls} call nodes, {totals.WrittenPositions} positions including dot receivers; role shown at {totals.ShownValue + totals.ShownCallable} slots of {totals.RoleProgramsShown} programs
              ({totals.ShownValue} value, including {totals.ReportedValue} unliftable-family reports; {totals.ShownCallable} callable: an available lift not made); not shown: {totals.NoRoleSensitiveReference} hold no
              role-sensitive reference, {totals.RefusedOrCallable} stay bare where a requested name is unbound (refused or callable);
              {totals.ReceiverOutsideSupply} receivers outside the argument supply; not read: {totals.CalleeNotRead} with no static callee classification, {totals.PositionNotRead} after an inserted spread, {totals.SynthesizedCallSlots} of a call
              the parser synthesized, {totals.NoFinalCounterpartSlots} with no counterpart in the complete tree
            - declaration validity: {totals.CollisionLevels} declaring levels checked ({totals.ConflictingLevels} with a reported collision, {totals.ConflictingNames} names);
              {totals.ValidityChains} innermost chains checked ({totals.InvalidChains} invalid)
            - clause grouping: {grouping.Count} groups of {ClauseGroupingDifferential.Witnesses.Count} clause-grouping witnesses ({grouping.Count(static group => !group.IsFamily)} ordinary,
              {grouping.Count(static group => group.IsFamily)} families; {grouping.Count(static group => group.HasBranchOpenBesideOpenlessSibling)} with a first-clause open beside an open-less sibling);
              LanguageSpec: {corpusGrouping.Programs} programs, {corpusGrouping.RejectedPrograms} rejected by the parser ({corpusGrouping.RejectedProgramGroups} groups recorded there, not compared);
              {corpusGroups.Count} groups of {corpusGroups.Select(static group => group.Witness).Distinct().Count()} programs compared ({corpusGroups.Count(static group => !group.IsFamily)} ordinary, {corpusGroups.Count(static group => group.IsFamily)} families: {corpusGroups.Count(static group => group.IsFamily && group.Observed.Clauses.Count == 1)} of one clause,
              {corpusGroups.Count(static group => group.IsFamily && group.Observed.Clauses.Count == 2)} of two, {corpusGroups.Count(static group => group.IsFamily && group.Observed.Clauses.Count > 2)} of three or more; {corpusGroups.Count(static group => group.HasBranchOpenBesideOpenlessSibling)} with a first-clause open beside an open-less sibling)
              under {SharedClauseGroups(corpusGroups).Count} guards; excluded, no Lean spelling: {corpusGrouping.Exclusions.Count} groups ({string.Join("; ", corpusGrouping.Exclusions.GroupBy(static exclusion => exclusion.Reason).Select(static reason => $"{reason.Key}: {reason.Count()}"))})

            Regenerate from the repo root with:
              $env:KATLANG_REGENERATE_FRONT_END_DECISIONS = "1"
              dotnet test .\dotnet\KatLang.slnx --filter FrontEndDecisionLeanArtifact
            -/

            namespace FrontEndDecisionCases
            open KatLang


            """.ReplaceLineEndings("\n"));

        AppendSharedDefinitions(builder);
        AppendRoleTable(builder);
        AppendClauseGrouping(builder);

        var guardedIds = new List<string>();
        for (var index = 0; index < blocks.Count; index++)
        {
            var (body, members) = blocks[index];
            var first = members[0];
            builder.Append($"-- {first.Corpus}/{first.Id}: {first.Source.Replace("\n", " \\n ")}\n");
            if (members.Count > 1)
            {
                builder.Append($"-- the same levels and decisions, {members.Count - 1} more:\n");
                foreach (var line in Wrap(members.Skip(1).Select(static member => $"{member.Corpus}/{member.Id}")))
                    builder.Append($"--   {line}\n");
            }

            builder.Append(body.Replace(PrefixPlaceholder, $"p{index}", StringComparison.Ordinal));
            builder.Append('\n');
            guardedIds.AddRange(members.Select(static member => $"{member.Corpus}/{member.Id}"));
        }

        // One literal for all the corpora exceeds Lean's term-elaboration recursion limit.
        var partitions = new List<string>();
        foreach (var corpus in programs.GroupBy(static program => program.Corpus))
        {
            var list = $"{corpus.Key}GuardedIds";
            partitions.Add(list);
            SemanticExplorerLeanArtifactTests.AppendCountGuard(builder, list,
                guardedIds.Where(id => id.StartsWith(corpus.Key + "/", StringComparison.Ordinal)).ToList(),
                corpus.Count(program => program.Skip is null),
                $"Machine-checked partition count: {corpus.Key} ids from the block-emission loop against its corpus.");
        }

        builder.Append($"def guardedProgramIds : List String := {string.Join(" ++ ", partitions)}\n");
        builder.Append($"#guard guardedProgramIds.length == {totals.Programs}\n\n");
        SemanticExplorerLeanArtifactTests.AppendCountGuard(builder, "skippedProgramIds",
            skipped.Select(static program => $"{program.Corpus}/{program.Id}").ToList(), programs.Count - totals.Programs,
            "The programs that contribute no guard (the reasons are counted in the partition above).");

        builder.Append("end FrontEndDecisionCases\n");
        return builder.ToString();
    }

    private static void AppendSharedDefinitions(StringBuilder builder)
    {
        var prelude = FrontEndDecisionCorpus.PreludeProperties();
        builder.Append("/-- The outermost level of every chain: the property names of C#'s semantic prelude, which owns no parameter. -/\n");
        builder.Append($"def prelude : List OwnerLevel :=\n  [{{ parameters := [], properties := [{Names(prelude)}] }}]\n\n");
        builder.Append("""
            /-- Every member of Lean's own prelude is a property of that level, so a name the Lean evaluator would find
                there is one the chains below end in as well. -/
            def preludeMemberNames : List Ident :=
              match preludeAlg with
              | .mk _ _ _ properties _ _ => properties.map (·.name)
              | _ => []
            #guard !preludeMemberNames.isEmpty
            #guard preludeMemberNames.all (fun name => prelude.any (fun level => level.properties.contains name))

            """.ReplaceLineEndings("\n"));
        builder.Append("/- Lean's prelude is EXACTLY the builtins: a C# prelude member outside this list is one Lean does not model, and\n");
        builder.Append("   promotion is not asked about a name that resolves to it. -/\n");
        builder.Append($"#guard preludeMemberNames == [{Names(FrontEndDecisionCorpus.LeanPreludeNames)}]\n\n");
        builder.Append("""
            /-- What `elaborateOpenHead` produced, as comparable data (`Expr` has no `BEq`): whether the head is a
                parameter read, and its name. -/
            def openHead? : Expr -> Option (Bool × Ident)
              | .param name => some (true, name)
              | .resolve name => some (false, name)
              | _ => none

            /-- One clause of a family, by its head. `familyLiftingSignature?` reads the heads only, so every clause
                takes the same empty body. -/
            def clause (head : Pattern) : CondBranch := ⟨head, alg [] [] [] []⟩

            /-- `conflictingOwnedNames` of a chain's innermost level against the levels enclosing it. -/
            def ownedConflicts : List OwnerLevel -> List Ident
              | [] => []
              | owner :: ancestors => conflictingOwnedNames owner ancestors

            /-- The promotion probe at a static lookup site. Keep an ambiguous lookup distinct from a missing site,
                any other failure and an incomplete probe (which decides nothing, RUN-03). -/
            def promotionAt (site : Option (Algorithm × EvalCtx)) (name : Ident) : Option (EvalOutcome Bool) :=
              site.map fun (owner, ctx) => runEvalM (shouldTreatAsImplicitParam owner name ctx)

            def promotesIn (site : Option (Algorithm × EvalCtx)) (name : Ident) : Option Bool := do
              (← promotionAt site name).toOption

            def ambiguousAt (site : Option (Algorithm × EvalCtx)) (name : Ident) : Bool :=
              match promotionAt site name with
              | some (.error (.ambiguousOpen found _)) => found == name
              | _ => false

            /-- The lookup site of a chain no level of which writes an `open`: every level below the prelude as an algorithm
                declaring the level's property names, each wired under the one enclosing it as the evaluator wires a
                nested algorithm (`wireToCaller`) and pushed, outermost first. No lookup reads a property's body unless an
                open does, so the bodies are empty. The chain's outermost level, C#'s prelude, is Lean's own `preludeAlg`. -/
            def chainSite (chain : List OwnerLevel) : Algorithm × EvalCtx :=
              chain.dropLast.reverse.foldl
                (fun (site : Algorithm × EvalCtx) (level : OwnerLevel) =>
                  let wired := wireToCaller site.2
                    (alg [] [] (level.properties.map fun name => privateProp name (alg [] [] [] [])) [])
                  (wired, site.2.push wired))
                (preludeAlg, { callStack := [preludeAlg] })

            def promotes (chain : List OwnerLevel) (name : Ident) : Option Bool :=
              promotesIn (some (chainSite chain)) name

            inductive SiteStep where
              | property (name : Ident)
              | branch (family : Ident) (index : Nat)

            /-- The lookup site of a level of an encoded program, reached from the root by property and branch steps: the root wired
                under the prelude as `runResultM` wires it (declarations identified first), then each property body wired
                to its owner (`childOfInContext`) and pushed. -/
            def treeSite (program : Expr) (path : List SiteStep) : Option (Algorithm × EvalCtx) :=
              match (identifyPropertyExpr program).run' 0 with
              | .algorithmExpr root =>
                  let base : EvalCtx := { callStack := [preludeAlg] }
                  let wired := wireToCaller base root
                  path.foldlM
                    (fun (site : Algorithm × EvalCtx) step => do
                      let body ← match step with
                        | .property name => (site.1.lookupPropDefAny? name).map (·.alg)
                        | .branch name i => do
                            let family ← site.1.lookupPropDefAny? name
                            let branch ← family.alg.branches[i]?
                            pure branch.body
                      let child := childOfInContext site.1 body site.2
                      pure (child, site.2.push child))
                    (wired, base.push wired)
              | _ => none

            /-- FD-P1 CONTROL. Promotion is decided at detection, on declarations no pass has classified, so every probe over
                an encoded tree reads it BEFORE exposure classification (`_tree`). Where the tree the complete pipeline
                returns, after exposure classification, prints differently (`_classified`), each such probe is asked over it
                as well, at a site of its own (`_c`): it must answer as it did at detection, or, where
                `Promotion_FindsDeclarationsBeforeExposureClassifiesThem` pins it as exposure-sensitive, be refused there as
                a local-only read, because that tree makes the member or the provider its open names local-only. A
                generator that took the classified tree would get exactly those probes wrong. -/
            inductive AfterExposure where
              | promoted
              | resolved
              | ambiguous
              | refusedLocalOnly
              | incomplete
              | other
              deriving BEq, Repr

            /-- A local-only refusal, under any context an open's resolution wraps it in. -/
            def refusesLocalOnly : Error -> Bool
              | .localOnlyProperty .. => true
              | .withContext _ inner => refusesLocalOnly inner
              | _ => false

            def afterExposureAt (site : Option (Algorithm × EvalCtx)) (name : Ident) : AfterExposure :=
              match promotionAt site name with
              | some (.ok true) => .promoted
              | some (.ok false) => .resolved
              | some (.error (.ambiguousOpen found _)) => if found == name then .ambiguous else .other
              | some (.error error) => if refusesLocalOnly error then .refusedLocalOnly else .other
              | some .incomplete => .incomplete
              | none => .other

            /-- CLAUSE GROUPING (Q-35, decided 2026-11-30): whether Lean's own `Algorithm.elaborateClauseGroup`, applied to the
                ordered pre-grouping clauses the C# parser handed to `Algorithm.ElaborateClauseGroup`, builds exactly the
                algorithm that call returned. `Algorithm` has no `BEq`, so the two are compared whole through the total
                structural printer (`reprStr`, which the evaluator's structural keys read as well): ordinary or family, every
                parameter pattern, every open list (the family's own and each branch body's), the bodies' properties and rows,
                and the branches in order with their heads. -/
            def groupsAs (clauses : List CondBranch) (grouped : Algorithm) : Bool :=
              reprStr (Algorithm.elaborateClauseGroup clauses) == reprStr grouped

            /-- The historical X-10 shape (constitution PV-24, resolved 2026-09-29): the family ALSO owns its first branch's
                opens, which then reach every sibling branch through the family scope. -/
            def ownsFirstBranchOpens : Algorithm -> Algorithm
              | .conditional parent _ (first :: rest) declaration =>
                  .conditional parent (Algorithm.opens first.body) (first :: rest) declaration
              | other => other

            /-- For a family whose first clause writes an `open` beside a sibling that writes none: the comparison fails on
                the X-10 shape from either side — had C# returned it, or had Lean's helper built it. -/
            def exposesFirstBranchOpenLeak (clauses : List CondBranch) (grouped : Algorithm) : Bool :=
              !groupsAs clauses (ownsFirstBranchOpens grouped)
                && reprStr (ownsFirstBranchOpens (Algorithm.elaborateClauseGroup clauses)) != reprStr grouped


            """.ReplaceLineEndings("\n"));
    }

    /// <summary>
    /// CLAUSE GROUPING (Q-35; formal correspondence ledger FD-11): every group of every clause-grouping witness, then
    /// every group of the LanguageSpec programs the parser accepts, as <see cref="ClauseGroupingDifferential"/> read it
    /// from the parser's own grouping call — the clauses handed to <see cref="Algorithm.ElaborateClauseGroup"/> as a Lean
    /// <c>List CondBranch</c>, the call's result as a Lean <c>Algorithm</c> — with the guard that Lean's helper builds
    /// that result from those clauses, and, for a family whose first clause writes an <c>open</c> beside an open-less
    /// sibling, the guard that the X-10 shape fails the comparison. The witness groups are emitted one by one with their
    /// program's source (<c>g</c>); the LanguageSpec groups once per distinct printed text, each described and naming
    /// every group that shares it (<c>c</c>).
    /// </summary>
    private static void AppendClauseGrouping(StringBuilder builder)
    {
        var comparisons = ClauseGroupingDifferential.Comparisons;
        builder.Append(
            $"-- Algorithm.elaborateClauseGroup against the parser's own grouping call: {comparisons.Count} clause groups of " +
            $"{ClauseGroupingDifferential.Witnesses.Count} clause-grouping witnesses.\n");
        string? witness = null;
        for (var index = 0; index < comparisons.Count; index++)
        {
            var comparison = comparisons[index];
            var group = comparison.Observed;
            if (comparison.Witness != witness)
            {
                witness = comparison.Witness;
                var source = ClauseGroupingDifferential.Witnesses.Single(candidate => candidate.Id == witness).Source;
                builder.Append($"-- grouping/{witness}: {source.Replace("\n", " \\n ", StringComparison.Ordinal)}\n");
            }

            builder.Append(
                $"-- `{group.Name}`: {group.Clauses.Count} {(group.Clauses.Count == 1 ? "clause" : "clauses")}, " +
                $"{(comparison.IsFamily ? "a clause family" : "an ordinary algorithm")}\n");
            builder.Append($"def g{index}_clauses : List CondBranch := {comparison.LeanClauses}\n");
            builder.Append($"def g{index}_grouped : Algorithm := {comparison.LeanGrouped}\n");
            builder.Append($"#guard groupsAs g{index}_clauses g{index}_grouped\n");
            if (comparison.HasBranchOpenBesideOpenlessSibling)
                builder.Append($"#guard exposesFirstBranchOpenLeak g{index}_clauses g{index}_grouped\n");
        }

        // The LanguageSpec groups: one guard per distinct printed (clauses, result), first occurrence first, naming every
        // group that prints the same. Each group is described as C# grouped it: its heads in order, ordinary or family,
        // and where each open list sits.
        var corpus = ClauseGroupingDifferential.Corpus;
        var shared = SharedClauseGroups(corpus.Comparisons);
        builder.Append(
            $"\n-- The same comparison on every clause group of the {corpus.Programs - corpus.RejectedPrograms} LanguageSpec programs the parser accepts: " +
            $"{corpus.Comparisons.Count} groups under {shared.Count} guards; {corpus.Exclusions.Count} groups with no Lean spelling are not compared.\n");
        for (var index = 0; index < shared.Count; index++)
        {
            var members = shared[index];
            var first = members[0];
            builder.Append($"-- {first.Witness}: {ClauseGroupingDifferential.Describe(first.Observed)}\n");
            if (members.Count > 1)
            {
                builder.Append($"-- the same clauses and result, {members.Count - 1} more:\n");
                foreach (var line in Wrap(members.Skip(1).Select(static member => $"{member.Witness} `{member.Observed.Name}`")))
                    builder.Append($"--   {line}\n");
            }

            builder.Append($"def c{index}_clauses : List CondBranch := {first.LeanClauses}\n");
            builder.Append($"def c{index}_grouped : Algorithm := {first.LeanGrouped}\n");
            builder.Append($"#guard groupsAs c{index}_clauses c{index}_grouped\n");
            if (first.HasBranchOpenBesideOpenlessSibling)
                builder.Append($"#guard exposesFirstBranchOpenLeak c{index}_clauses c{index}_grouped\n");
        }

        builder.Append('\n');
    }

    /// <summary>
    /// Groups whose clauses and result print identically, in first-occurrence order: one guard checks them all, as one
    /// block checks every program whose levels and decisions are identical. Nothing is sampled.
    /// </summary>
    private static List<List<ClauseGroupComparison>> SharedClauseGroups(IReadOnlyList<ClauseGroupComparison> comparisons)
        => comparisons
            .GroupBy(static comparison => (comparison.LeanClauses, comparison.LeanGrouped))
            .Select(static same => same.ToList())
            .ToList();

    /// <summary>
    /// The whole <c>liftingSlotRole</c> table against <see cref="FormulaLiftingRoles.SlotRole"/>: every callee kind
    /// (each builtin its own), every position of <see cref="RolePositions"/>, known and after a spread.
    /// </summary>
    private static void AppendRoleTable(StringBuilder builder)
    {
        builder.Append($"-- liftingSlotRole: every callee kind, supplied positions 0..{RolePositions - 1}, position known (true) and after a spread (false).\n");
        var callees = new List<(string Lean, LiftingCallee Callee)>
        {
            (".dynamic", LiftingCallee.Dynamic),
            (".user", LiftingCallee.User),
            (".family", LiftingCallee.Family),
            (".strictValue", LiftingCallee.StrictValue),
        };
        foreach (var builtin in Enum.GetValues<BuiltinId>())
            callees.Add(($"(.builtin .{builtin}Builtin)", LiftingCallee.OfBuiltin(builtin)));

        foreach (var (lean, callee) in callees)
        {
            foreach (var known in new[] { true, false })
            {
                var roles = Enumerable.Range(0, RolePositions)
                    .Select(position => FormulaLiftingRoles.SlotRole(callee, position, known) == LiftingRole.Callable ? ".callable" : ".value");
                builder.Append(
                    $"#guard (List.range {RolePositions}).map (fun position => liftingSlotRole {lean} position {(known ? "true" : "false")}) == " +
                    $"[{string.Join(", ", roles)}]\n");
            }
        }

        builder.Append($"-- {callees.Count} callee kinds, {callees.Count * 2 * RolePositions} roles.\n\n");
    }

    /// <summary>
    /// Stands for a block's definition prefix until its block index is known. A control character, which
    /// <see cref="LeanAstEncoder.QuoteString"/> refuses, so no emitted name can contain it.
    /// </summary>
    private const string PrefixPlaceholder = "\u0001";

    private static IEnumerable<string> Wrap(IEnumerable<string> ids)
    {
        var line = new StringBuilder();
        foreach (var id in ids)
        {
            if (line.Length > 0 && line.Length + id.Length + 2 > 110)
            {
                yield return line.ToString();
                line.Clear();
            }

            if (line.Length > 0)
                line.Append(", ");
            line.Append(id);
        }

        if (line.Length > 0)
            yield return line.ToString();
    }

    /// <summary>Where a level's promotion decisions are asked.</summary>
    private enum SiteKind
    {
        /// <summary>Not guarded (see the partition).</summary>
        None,

        /// <summary>Over the owner chain: no level of the chain writes an <c>open</c>.</summary>
        Chain,

        /// <summary>Over the encoded pre-exposure tree, at the level's property or clause-branch path.</summary>
        Tree,
    }

    private static SiteKind PromotionSite(FrontEndProgram program, FrontEndLevel level)
        => !level.HasOpens ? SiteKind.Chain
            : program.Tree is not null && level.Path is not null ? SiteKind.Tree
            : SiteKind.None;

    /// <summary>
    /// FD-P1: whether the program's tree probes are asked over the complete pipeline's tree too — the tree after
    /// exposure classification prints differently from the one the probes read. Where both print alike, every probe
    /// over the classified tree would be its own guard again.
    /// </summary>
    private static bool HasExposureControl(FrontEndProgram program)
        => program.Tree is not null && program.ClassifiedTree is not null && !string.Equals(program.Tree, program.ClassifiedTree, StringComparison.Ordinal);

    /// <summary>The asked probes of a program the FD-P1 control asks over its classified tree, with their levels.</summary>
    private static IEnumerable<(FrontEndLevel Level, FrontEndPromotion Promotion)> ExposureControlProbes(FrontEndProgram program)
        => HasExposureControl(program)
            ? program.Levels
                .Where(level => PromotionSite(program, level) == SiteKind.Tree)
                .SelectMany(static level => level.Promotions.Where(static promotion => promotion.IsAsked).Select(promotion => (level, promotion)))
            : [];

    /// <summary>Whether the probe is one <see cref="ExposureSensitivePromotions"/> pins.</summary>
    private static bool IsExposureSensitive(FrontEndProgram program, FrontEndLevel level, string name)
        => ExposureSensitivePromotions.Contains(($"{program.Corpus}/{program.Id}", level.Index, name));

    /// <summary>One program's level definitions and guards, with <see cref="PrefixPlaceholder"/> for the definition prefix.</summary>
    private static string RenderProgram(FrontEndProgram program)
    {
        var builder = new StringBuilder();
        const string prefix = PrefixPlaceholder;

        // A level's definition IS its chain: the level consed onto its enclosing level's chain.
        string Chain(FrontEndLevel? level, bool callable) => level is null || level.Index < 0
            ? "prelude"
            : $"{prefix}_{level.Index}{(callable && HasCallableVariant(level) ? "c" : "")}";

        // The chain the collision validator checks a level's declarations against: the root's own, with its phantom
        // signature; every other level's callable chain.
        string CollisionChain(FrontEndLevel level) => Chain(level, callable: !level.IsNeverCalledRoot);

        foreach (var level in program.Levels)
        {
            builder.Append($"def {Chain(level, callable: false)} : List OwnerLevel := {Level(level, callable: false)} :: {Chain(level.Parent, callable: false)}\n");
        }

        // The callable chain differs only where the never-called root's signature is omitted, and is emitted only
        // for the levels an open head is classified in or whose declarations are checked against it, and the levels
        // enclosing them.
        var callableLevels = new HashSet<FrontEndLevel>();
        foreach (var level in program.Levels.Where(static level => HasCallableVariant(level)
                     && (level.HasOpenHead || !level.IsNeverCalledRoot && (GuardsCollisions(level) || GuardsValidity(level)))))
        {
            for (var current = level; current is not null && current.Index >= 0; current = current.Parent)
                callableLevels.Add(current);
        }

        foreach (var level in program.Levels.Where(callableLevels.Contains))
        {
            builder.Append($"def {Chain(level, callable: true)} : List OwnerLevel := {Level(level, callable: true)} :: {Chain(level.Parent, callable: true)}\n");
        }

        // A level whose chain writes an open asks promotion over the encoded tree, at a site of its own.
        var treeLevels = program.Levels
            .Where(level => PromotionSite(program, level) == SiteKind.Tree && level.Promotions.Any(static promotion => promotion.IsAsked))
            .ToList();
        string Steps(FrontEndLevel level) => string.Join(", ", level.Path!.Select(step => step.Branch is { } index
            ? $".branch {LeanAstEncoder.QuoteString(step.Property)} {index}"
            : $".property {LeanAstEncoder.QuoteString(step.Property)}"));
        if (treeLevels.Count > 0)
        {
            builder.Append($"def {prefix}_tree : Expr :=\n  {program.Tree}\n");
            foreach (var level in treeLevels)
                builder.Append($"def {prefix}_s{level.Index} : Option (Algorithm × EvalCtx) := treeSite {prefix}_tree [{Steps(level)}]\n");
        }

        // FD-P1 CONTROL: where the complete pipeline's tree, after exposure classification, prints differently, the same
        // probes are asked over it, at sites of their own (an identical print would give every probe its own answer).
        var controlled = treeLevels.Count > 0 && HasExposureControl(program);
        if (controlled)
        {
            builder.Append($"def {prefix}_classified : Expr :=\n  {program.ClassifiedTree}\n");
            foreach (var level in treeLevels)
                builder.Append($"def {prefix}_c{level.Index} : Option (Algorithm × EvalCtx) := treeSite {prefix}_classified [{Steps(level)}]\n");
        }

        var guards = new List<string>();
        var multiplicity = new Dictionary<string, int>(StringComparer.Ordinal);
        void Guard(string guard)
        {
            if (multiplicity.TryGetValue(guard, out var count))
            {
                multiplicity[guard] = count + 1;
                return;
            }

            multiplicity.Add(guard, 1);
            guards.Add(guard);
        }

        foreach (var occurrence in program.Occurrences)
        {
            var name = LeanAstEncoder.QuoteString(occurrence.Name);
            if (occurrence.Site == FrontEndSite.OpenHead)
            {
                var chain = Chain(occurrence.Level, callable: true);
                Guard($"#guard selectOwnedDeclaration {chain} {name} == {occurrence.Owned}");
                Guard($"#guard openHead? (elaborateOpenHead {chain} {name}) == some ({(occurrence.IsParameter ? "true" : "false")}, {name})");
            }
            else
            {
                var chain = Chain(occurrence.Level, callable: false);
                Guard($"#guard selectOwnedDeclaration {chain} {name} == {occurrence.Owned}");
                Guard($"#guard elaboratesToParameter {chain} {name} == {(occurrence.IsParameter ? "true" : "false")}");
            }
        }

        foreach (var level in program.Levels)
        {
            var site = PromotionSite(program, level);
            foreach (var promotion in level.Promotions.Where(static promotion => promotion.IsAsked))
            {
                var expected = promotion.Class == FrontEndPromotionClass.Promoted ? "some true" : "some false";
                var name = LeanAstEncoder.QuoteString(promotion.Name);
                var probe = site switch
                {
                    SiteKind.Chain => $"promotes {Chain(level, callable: false)} {name}",
                    SiteKind.Tree => $"promotesIn {prefix}_s{level.Index} {name}",
                    _ => null,
                };
                if (probe is null)
                {
                    Guard($"-- promotion at level {level.Index} of {name} omitted ({program.TreeSkipReason ?? "no property path"})");
                    continue;
                }

                if (promotion.Class == FrontEndPromotionClass.AmbiguousOpen)
                    Guard($"#guard ambiguousAt {prefix}_s{level.Index} {name}");
                else
                    Guard($"#guard {probe} == {expected}");

                if (controlled && site == SiteKind.Tree)
                {
                    // The same probe over the classified tree: the answer it gave at detection, or, for a probe pinned as
                    // exposure-sensitive, a local-only refusal (the answer a generator that took this tree would compare).
                    var control = IsExposureSensitive(program, level, promotion.Name) ? ".refusedLocalOnly"
                        : promotion.Class switch
                        {
                            FrontEndPromotionClass.Promoted => ".promoted",
                            FrontEndPromotionClass.AmbiguousOpen => ".ambiguous",
                            _ => ".resolved",
                        };
                    Guard($"#guard afterExposureAt {prefix}_c{level.Index} {name} == {control}");
                }
            }

            foreach (var forwarding in level.Forwardings)
            {
                var source = forwarding.Kind switch
                {
                    FrontEndForwardingKind.Own => ".ownParameter",
                    FrontEndForwardingKind.Captured => $".capturedParameter {forwarding.Level}",
                    FrontEndForwardingKind.Forwarded => ".forwardedParameter",
                    FrontEndForwardingKind.Unavailable => ".unavailable",
                    _ => throw new InvalidOperationException($"Unknown forwarding source {forwarding.Kind}."),
                };
                // The name is the callee's own name for the binding (the collector refuses a read under any other).
                Guard($"#guard forwardingSource {Chain(level, callable: false)} {(level.Infers ? "true" : "false")} {LeanAstEncoder.QuoteString(forwarding.Name)} == {source}");
            }
        }

        foreach (var role in program.SlotRoles)
        {
            Guard($"#guard liftingSlotRole {CalleeKindTerm(role.Kind)} {role.Position} {(role.PositionKnown ? "true" : "false")} == " +
                $"{(role.Role == LiftingRole.Value ? ".value" : ".callable")} -- {LeanComment(role.Callee)}: {LeanComment(role.Reference)}");
        }

        if (program.Lifts.MultiNameRefusals > 0)
        {
            Guard($"-- {program.Lifts.MultiNameRefusals} refused forward(s) not attributed: {program.Lifts.MultiNameRefusalNames} unbound names share the bare reference(s)");
        }

        foreach (var refusal in program.BareRefusals.Where(static refusal => refusal.Attributed.Count < refusal.Reports))
        {
            Guard($"-- bare forwarding of {LeanComment(refusal.Callee)} refused at level {refusal.Level.Index}: {refusal.Reports - refusal.Attributed.Count} report(s) of a pattern's form (bareForwardingArgument, not forwardingSource)");
        }

        foreach (var level in program.Levels.Where(GuardsCollisions))
            Guard($"#guard ownedConflicts {CollisionChain(level)} == [{Names(level.Conflicts)}]");
        foreach (var level in program.Levels.Where(GuardsValidity))
            Guard($"#guard validOwnedDeclarations {CollisionChain(level)} == {(ValidityExpected(level) ? "true" : "false")}");

        foreach (var guard in guards)
            builder.Append(multiplicity[guard] == 1 ? $"{guard}\n" : $"{guard} -- x{multiplicity[guard]}\n");

        foreach (var family in program.Families)
        {
            builder.Append(family.SkipReason is { } reason
                ? $"-- family {family.Name}: not guarded ({reason})\n"
                : $"#guard familyLiftingSignature? [{family.LeanHeads}] == {family.Expected} -- family {family.Name}\n");
        }

        return builder.ToString();
    }

    /// <summary>A callee kind as a Lean <c>LiftingCalleeKind</c> term, spelled as the role table spells it.</summary>
    private static string CalleeKindTerm(LiftingCallee callee) => callee.Kind switch
    {
        LiftingCalleeKind.Dynamic => ".dynamic",
        LiftingCalleeKind.User => ".user",
        LiftingCalleeKind.Family => ".family",
        LiftingCalleeKind.StrictValue => ".strictValue",
        LiftingCalleeKind.Builtin => $"(.builtin .{callee.Builtin}Builtin)",
        _ => throw new InvalidOperationException($"Unknown callee kind {callee.Kind}."),
    };

    /// <summary>A written name inside a Lean line comment: one line, as written.</summary>
    private static string LeanComment(string text) => text.ReplaceLineEndings(" ");

    /// <summary>Whether the level's callable chain differs from its chain: it lies under a never-called root that infers or receives a name.</summary>
    private static bool HasCallableVariant(FrontEndLevel level)
    {
        for (var current = level; current is not null; current = current.Parent)
        {
            if (current.IsNeverCalledRoot)
                return current.Parameters.Count > 0 || current.Forwarded.Count > 0;
        }

        return false;
    }

    /// <summary>
    /// The levels of a level's collision chain, innermost first, each with whether its signature counts there: the
    /// never-called root's counts only against the root's own declarations.
    /// </summary>
    private static IEnumerable<(FrontEndLevel Level, bool Signed)> CollisionChainOf(FrontEndLevel tip)
    {
        for (var current = tip; current is { Index: >= 0 }; current = current.Parent)
            yield return (current, !current.IsNeverCalledRoot || ReferenceEquals(current, tip));
    }

    private static bool Signs(FrontEndLevel level, bool signed) => signed && (level.Parameters.Count > 0 || level.Forwarded.Count > 0);

    /// <summary>
    /// Whether the level's declarations are checked: it declares a property and some level of its collision chain
    /// binds a name (otherwise no property can conflict, in Lean or in C#).
    /// </summary>
    private static bool GuardsCollisions(FrontEndLevel level)
        => level.Conflicts.Count > 0 || level.Properties.Count > 0 && CollisionChainOf(level).Any(static entry => Signs(entry.Level, entry.Signed));

    /// <summary>
    /// Whether the validity of the level's collision chain is checked: the level is innermost (no level is declared
    /// under it) and some level of the chain declares a property at or below a level that binds a name there.
    /// </summary>
    private static bool GuardsValidity(FrontEndLevel level)
    {
        if (level.HasChildLevel)
            return false;
        var declaresBelow = false;
        foreach (var (current, signed) in CollisionChainOf(level))
        {
            declaresBelow |= current.Properties.Count > 0;
            if (declaresBelow && Signs(current, signed))
                return true;
        }

        return false;
    }

    /// <summary>
    /// C#'s validity of the level's collision chain: no collision reported at any level of it whose declarations are
    /// checked against it — every level but a never-called root above the innermost one, whose signature is omitted
    /// there.
    /// </summary>
    private static bool ValidityExpected(FrontEndLevel level)
        => CollisionChainOf(level).All(static entry => !entry.Signed && entry.Level.IsNeverCalledRoot || entry.Level.Conflicts.Count == 0);

    private static string Level(FrontEndLevel level, bool callable)
    {
        var phantom = callable && level.IsNeverCalledRoot;
        var parameters = phantom ? [] : level.Parameters;
        var forwarded = phantom || level.Forwarded.Count == 0 ? "" : $", forwarded := [{Names(level.Forwarded)}]";
        return $"{{ parameters := [{Names(parameters)}], properties := [{Names(level.Properties)}]{forwarded} }}";
    }

    private static string Names(IEnumerable<string> names) => string.Join(", ", names.Select(LeanAstEncoder.QuoteString));
}
