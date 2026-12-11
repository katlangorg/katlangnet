using System.Security.Cryptography;
using System.Text;
using KatLang.ParserFuzz;

namespace KatLang.Tests;

using Mode = PropertyExposureResolver.SettlementShareMode;

/// <summary>
/// THE CONSULTED LEVEL IS A LANDING (<c>docs/design/language-rules/evaluator-and-hosting.md</c>, SETTLEMENT SHARE; C# exposure
/// implementation only, no Lean rule). When the site's chain holds an open target's consulted level, the walk is settled AT that
/// level (owner decision Q2). Finding the level is therefore a site lookup that lands at its depth, exactly as finding an owner
/// there does. Before November 28 2026 it landed nowhere. A settlement keyed ABOVE the consulted level, such as a navigated
/// member's seed anchored at a shared ancestor, took the walk from a reader inside the level and was kept as answering every
/// site. It then answered a reader outside the level, which checks the walk from a shallower shared level, where the consulted
/// level's owners are on no level of its chain. That reader published those requirements with owner depth -1: a capture with no
/// reachable owning activation, which the evaluator refuses wherever the member is read. This breaks THE INVARIANT of owner
/// decision Q1 that <see cref="ExposureCensus.CensusRunner.UnsuppliedRequirements"/> checks. The unshared settlement charges
/// that reader nothing of the consulted level, because such a check can never pass from there (Q1). The healthy result omits
/// the requirement entirely, and a same-named parameter of the reader's own owner keeps its own, reachable capture.
/// <para>The off-chain decision's archived differential found the defect on the fuzz input <c>g44_03532.kat</c>
/// (<c>docs/design/offchain-exposure-owner-decision-brief-2026-11.md</c>): production and the exact-metadata S1 variant published
/// four <c>z@-1</c> captures that the unshared settlement omits. An owner lookup that finds no owner still raises no landing;
/// since the owner decision of 2026-11-29 (option C of that brief) it is recorded in the settlement's absence record, and a
/// path written in a selected member's body is checked where that body's scope and the reader's chain meet
/// (<see cref="OffChainExposureDecisionTests"/>, <see cref="ExposureCheckSiteTests"/>): the landing rule here is unchanged, and
/// two expectations of the clean program below moved with the check site, as their tests say.</para>
/// <para>Under the check-site rule the archived input and the clean program no longer depend on the landing: their reader
/// inside the level navigates into a sibling, whose member is checked from the level both chains share, and a scratch
/// build without the landing publishes the same metadata for both. The landing is still the only record that keeps a
/// settlement keyed above the level apart from readers outside it when a reader inside the level RE-ENTERS it by name
/// (2026-12-01): see the re-entry shapes below.</para>
/// </summary>
public sealed class ExposureConsultedLevelLandingTests
{
    // ── Harness ─────────────────────────────────────────────────────────────

    private static T InMode<T>(Mode mode, Func<T> work)
    {
        var previous = PropertyExposureResolver.SettlementShareModeForTesting.Value;
        PropertyExposureResolver.SettlementShareModeForTesting.Value = mode;
        try { return work(); }
        finally { PropertyExposureResolver.SettlementShareModeForTesting.Value = previous; }
    }

    internal sealed record Published(Diagnostic[] Diagnostics, string Metadata, Algorithm.User Root,
        FrontEndTraversalObservations Observations);

    /// <summary>
    /// The archived comparison's front-end settings: <see cref="Parser.ParseObserved"/> with default options apart from a
    /// source-processing token. The diagnostics are kept, as a recovery tree's metadata is published with them.
    /// The parse fingerprint includes the exposure of declarations inside expressions. The requirement fingerprint
    /// adds their required names and capture depths, and covers the stored children of aliases.
    /// </summary>
    internal static Published Parse(string source, Mode mode)
        => InMode(mode, () =>
        {
            var observations = new FrontEndTraversalObservations();
            using var cancellation = new CancellationTokenSource();
            var parsed = Parser.ParseObserved(source, new RunOptions { SourceProcessingCancellationToken = cancellation.Token }, observations);
            var metadata = FrontEndFingerprint.ComputeParseResult(parsed.Root, parsed.Diagnostics)
                + "\n" + FrontEndMemoryProbe.RequirementFingerprint(parsed.Root);
            return new Published([.. parsed.Diagnostics], metadata, parsed.Root, observations);
        });

    /// <summary>
    /// Every share mode publishes the unshared settlement's diagnostics and metadata, for every declaration of the tree,
    /// those written inside expressions included, and none of them publishes a requirement that no level of its chain can
    /// supply.
    /// </summary>
    internal static Published AssertEveryModeIsTheUnsharedSettlement(string source)
    {
        var unshared = Parse(source, Mode.Unshared);
        var production = Parse(source, Mode.Footprint);
        Assert.Empty(ExposureCensus.CensusRunner.UnsuppliedRequirements(unshared.Root));
        foreach (var published in new[] { production, Parse(source, Mode.ExactBoundOwners) })
        {
            Assert.Empty(ExposureCensus.CensusRunner.UnsuppliedRequirements(published.Root));
            Assert.Equal(unshared.Diagnostics, published.Diagnostics);
            Assert.Equal(unshared.Metadata, published.Metadata);
        }

        return production;
    }

    // The one declaration named `name` anywhere in the tree, those written inside expressions included, by the harness's
    // one requirement walk.
    private static Property Declared(Algorithm root, string name)
    {
        var finder = new DeclarationFinder(name);
        finder.VisitAlgorithm(root);
        return Assert.Single(finder.Found);
    }

    private sealed class DeclarationFinder(string name) : PublishedRequirementWalker
    {
        public List<Property> Found { get; } = [];

        protected override void VisitRequirements(Property property)
        {
            if (property.Name == name)
                Found.Add(property);
        }
    }

    private static Property Member(Algorithm root, params string[] path) => ExposureOpenChainComplexityTests.Member(root, path);

    private static void AssertRequires(Property property, params (string Name, int Depth)[] requirements)
        => ExposureOpenChainComplexityTests.AssertRequires(property, requirements);

    internal static async Task<RunResult[]> BothEngines(string source)
    {
        // A clean source, or one the front end refuses only for its never-passing reads (owner decision of 2026-12-09,
        // Option B): every engine refuses those before running, which Outcome renders.
        SourceProvenance.ParseAllowingNeverPassingReads(source);
        return await EveryEngine(source);
    }

    /// <summary>
    /// The sync engine, the async engine with a sync-only configuration and the async twin, without the provenance gate
    /// of <see cref="BothEngines"/>: for a caller that asserts how a recovery tree is refused.
    /// </summary>
    internal static async Task<RunResult[]> EveryEngine(string source)
    {
        // RunAsync with a sync-only configuration delegates to the sync evaluator; an unused async operation routes the
        // run through the async twin.
        var operations = HostOperations.Create(HostOperation.CreateAsync("UnusedConsultedLevelProbe",
            static (_, _) => throw new InvalidOperationException("The route marker must never execute.")));
        return [KatLangEngine.Run(source), await KatLangEngine.RunAsync(source),
            await KatLangEngine.RunAsync(source, new RunOptions { HostOperations = operations })];
    }

    internal static string Outcome(RunResult result)
    {
        if (result is RunResult.Success success)
            return success.ToDisplayString();
        if (result is RunResult.ParseFailure refused)
        {
            // The first never-passing read, in source order, names the member.
            var first = refused.Errors[0];
            var member = first.Message.Split('\'')[1];
            NeverPassingReadTests.AssertRefusedBeforeRunning(refused, member, first.Span!.Value.Start.Line, first.Span.Value.Start.Column);
            return "refused before running at " + member;
        }

        var error = Assert.Single(Assert.IsType<RunResult.EvalFailure>(result).Errors);
        Assert.Equal(KatLangErrorCode.LocalOnlyProperty, error.Code);
        var inner = error.Source;
        while (inner is EvalError.WithContext context)
            inner = context.Inner;
        return "refused at " + Assert.IsType<EvalError.LocalOnlyProperty>(inner).PropertyName;
    }

    // ── The fuzz input ──────────────────────────────────────────────────────

    /// <summary>
    /// The archived input <c>g44_03532.kat</c> verbatim (SHA-256 <c>B554439651DBF4ACA5F6055EB9061C1BF68D854903E030D6B20B17246F736E3B</c>
    /// with LF lines and a final LF). It needs no module input.
    /// </summary>
    internal const string FuzzInput = """
        Y(q, z) = C
        P(x) = {
          M = {
            public C(p, x) = x
            public Y = {
              L = {
                open M.N, P.C.L
                public Q(x, z) = x
                public N = Q - M
                public Y(z) = B.Y(z)
                public M = M
                N(X) - x - P + B * C - x * M * x
              }
              C(L.X)
            }
            Q
          }
          public Y(p) = {
            open Y.A
            public X = { C.N.B } - C + p - P - Y.X
            public P = {
              open P.C
              public N(z) = L
              public M = { { M } }
              P - N + 0 - 1 + M - M
            }
            public C(y, q) = {
              C(q, z) = {
                public B(z) = y - P.P.Y * P + L + z
                X.A - M.A
              }
              public N = {
                A = { { { y } } } - N.B.Y(L) - P - P.C * L
                public L = M - P(Q) * p
                public X = { 8 }
                public Q(z) = Q(Y)
                p - 3 + 4
              }
              X
            }
            X.Y
          }
          public N(x, q) = P.P.P
          L(z, q) = {
            public C = C + N + x * x * z + q + Y(Q.C(Y))
            x
          }
          N
        }
        L = {
          open Q
          public B = L.X
          X(z, x) = {
            Q = {
              open X.X
              public P(z) = {
                open B
                public P = P
                public C = L(L) - M.L.Y - A.P * P.M
                public Y = C
                Q(N) * A(9)
              }
              X + L + C.L - B(X(L)) * Y.A - L.L.Y
            }
            N
          }
          Y(y) = { y }
          P.Y.Y - N + { C.L } * 2
        }
        B(y, z) = {
          public X = {
            P = {
              open C.C
              public Q(p) = {
                B = y - Q + 6 + Y.Q.L(Q) + 6
                public Y(p) = A + y * C + M({ y }) + y
                public A(p, y) = P + z
                Q = 1
                { P.Q }
              }
              P.N - A(z) * { M(N) } * z + A.X(X.B)
            }
            y
          }
          Q(q) = {
            public B(p) = {
              open C.B, C.B
              B = X.A
              public P(x, z) = Y * L.M + B.A.M
              M = M
              Q.N
            }
            L(z) = {
              open Y, X.C
              M = {
                X = C.M
                public N = 7
                B = L * P.X.M * Y
                public M = N.B.Y(A)
                Q
              }
              N(p) = z
              public X = {
                public C = P.Q - 4 + M(A(P)) + N + Q.C
                public A = A * z + q * { C }
                C.B
              }
              C
            }
            public P(p, z) = {
              public X = {
                X = B * y
                public C = M.Q
                public B = Y.C - A.A * y * B.N.A - p - { q } * P
                Y.C.L + N.C - A
              }
              N(q) = q - Y({ M }) + Q - P * Y.C(X(X.B)) - q * Q.L.M
              A + 5 * Y * P(C) * { { y } } - C.C
            }
            { A }
          }
          L
        }
        N

        """;

    // The input's diagnostics, in reporting order: recovery publishes the metadata below WITH them.
    private static readonly string[] FuzzInputDiagnostics =
    [
        "UndeclaredIdentifier [1:11, 1:12)",
        "UndeclaredIdentifier [30:11, 30:12)",
        "UndeclaredIdentifier [76:31, 76:32)",
        "UndeclaredIdentifier [76:35, 76:36)",
        "UndeclaredIdentifier [89:36, 89:37)",
        "UndeclaredIdentifier [108:7, 108:8)",
        "UndeclaredIdentifier [118:7, 118:8)",
        "UndeclaredIdentifier [118:21, 118:22)",
        "UndeclaredIdentifier [117:39, 117:40)",
        "UnforwardableParameter [23:21, 23:22)",
        "UnforwardableParameter [39:7, 39:8)",
        "UnforwardableParameter [48:3, 48:4)",
        "ParameterPropertyCollision [59:16, 59:17)",
        "ParameterPropertyCollision [8:16, 8:17)",
        "ParameterPropertyCollision [77:16, 77:17)",
        "UnresolvedOpenTarget [51:8, 51:9)",
        "UnresolvedOpenTarget [55:12, 55:15)",
        "IllegalInOpen [57:14, 57:15)",
        "UnresolvedOpenTarget [7:14, 7:17)",
        "UnresolvedOpenTarget [7:19, 7:24)",
        "UnresolvedOpenTarget [19:10, 19:13)",
        "UnresolvedOpenTarget [22:12, 22:15)",
        "UnresolvedOpenTarget [73:12, 73:15)",
        "UnresolvedOpenTarget [87:12, 87:15)",
        "UnresolvedOpenTarget [87:17, 87:20)",
        "IllegalInOpen [94:12, 94:13)",
        "IllegalInOpen [94:15, 94:18)",
    ];

    /// <summary>
    /// The archived input. <c>B.Q.L(z)</c> holds <c>open Y, X.C</c>, and its member <c>M.B</c> reads <c>P.X.M</c>. That navigates
    /// into its sibling <c>P(p, z)</c>, whose seed reads <c>Q.L.M</c> back, and <c>Q.L</c>'s seed holds the walk of <c>X.C</c>.
    /// From <c>M.B</c> the walk is settled at <c>L</c>, its consulted level, and charges <c>L</c>'s <c>z</c>. <c>P</c>'s own
    /// members read the same anchored seed, where <c>L</c> is on no level of their chain. Production published that <c>z</c>
    /// on <c>P.X</c>, <c>P.X.X</c>, <c>P.X.B</c> and <c>P.N</c> with owner depth -1, next to their own <c>z</c> of <c>P</c>. Now
    /// they keep only their own, as the unshared settlement does, and the reader inside <c>L</c> keeps <c>L</c>'s.
    /// </summary>
    [Fact]
    public void TheFuzzInput_PublishesEveryCaptureAtAReachableOwner_InEveryShareMode()
    {
        Assert.Equal("B554439651DBF4ACA5F6055EB9061C1BF68D854903E030D6B20B17246F736E3B",
            Convert.ToHexString(SHA256.HashData(Encoding.UTF8.GetBytes(FuzzInput))));
        var published = AssertEveryModeIsTheUnsharedSettlement(FuzzInput);
        Assert.Equal(FuzzInputDiagnostics, published.Diagnostics.Select(diagnostic => $"{diagnostic.Code} {diagnostic.Span}"));

        var root = published.Root;
        AssertRequires(Member(root, "B", "Q", "P", "X"), ("p", 0), ("q", 1), ("y", 2), ("z", 0));
        AssertRequires(Member(root, "B", "Q", "P", "X", "X"), ("A", 0), ("p", 1), ("q", 2), ("y", 3), ("z", 1));
        AssertRequires(Member(root, "B", "Q", "P", "X", "B"), ("A", 0), ("p", 1), ("q", 2), ("y", 3), ("z", 1));
        AssertRequires(Member(root, "B", "Q", "P", "N"), ("p", 0), ("q", 1), ("y", 2), ("z", 0));
        // The reader inside the consulted level: L's own z, one level up from M, is a real requirement.
        AssertRequires(Member(root, "B", "Q", "L", "M", "B"), ("q", 2), ("y", 3), ("z", 1));
        AssertRequires(Member(root, "B", "Q", "L", "N"), ("z", 0));
    }

    /// <summary>
    /// The archived input minimized line by line while production kept a negative depth, with its braces closed (LF lines
    /// and a final LF). The frontend fuzz corpus holds it as the seed <c>px_consulted_level_reader</c>
    /// (<see cref="FrontEndCaptureOwnerDepthInvariantTests"/>).
    /// </summary>
    internal const string MinimizedInput = """
        Q(q) = {
          public B(p) = {
          }
          L(z) = {
            open Y, X.C
            B = L * P.X.M * Y
            public X = {
              public C = P.Q - 4 + M(A(P)) + N + Q.C
              public A = A * z + q * { C }
            }
          }
          public P(p, z) = {
            public X = {
              Y.C.L + N.C - A
              N(q) = q - Y({ M }) + Q - P * Y.C(X(X.B)) - q * Q.L.M
            }
          }
        }

        """;

    /// <summary>
    /// The input minimized line by line while production kept a negative depth, with its braces closed. It keeps that shape
    /// and seven recovery diagnostics, among them the unresolved <c>open Y</c> and the illegal <c>open X.C</c>, whose walk is
    /// still settled. <c>P.X</c> and its member <c>N</c> keep <c>P</c>'s <c>z</c> at its own depth, and the reader
    /// <c>L.B</c> keeps <c>L</c>'s.
    /// </summary>
    [Fact]
    public void TheMinimizedInput_ChargesAReaderOutsideTheConsultedLevelNothingOfIt()
    {
        const string source = MinimizedInput;
        string[] diagnostics =
        [
            "ExplicitParametersRequireOutput [1:3, 1:4)",
            "ExplicitParametersRequireOutput [2:12, 2:13)",
            "ExplicitParametersRequireOutput [4:5, 4:6)",
            "ExplicitParametersRequireOutput [12:12, 12:13)",
            "UndeclaredIdentifier [15:59, 15:60)",
            "UnresolvedOpenTarget [5:10, 5:11)",
            "IllegalInOpen [5:13, 5:16)",
        ];
        var published = AssertEveryModeIsTheUnsharedSettlement(source);
        Assert.Equal(diagnostics, published.Diagnostics.Select(diagnostic => $"{diagnostic.Code} {diagnostic.Span}"));

        var root = published.Root;
        AssertRequires(Member(root, "Q", "P", "X"), ("p", 0), ("q", 1), ("z", 0));
        AssertRequires(Member(root, "Q", "P", "X", "N"), ("C", 0), ("Y", 0), ("p", 1), ("q", 2), ("z", 1));
        AssertRequires(Member(root, "Q", "L", "B"), ("q", 1), ("z", 0));
        AssertRequires(Member(root, "Q", "L", "X", "A"), ("q", 2), ("z", 1));
    }

    // ── A clean program of the same shape ───────────────────────────────────

    /// <summary>
    /// The shape without a diagnostic. <c>L(z)</c> opens <c>T.U</c>, whose value reads <c>z</c> and <c>q</c>. Its reader
    /// <c>B</c> navigates into the sibling <c>P</c>, whose <c>X</c> passes <c>Q.L</c> to <c>Apply</c>, so <c>L</c>'s own seed,
    /// with the walk, is settled at the root from both. <c>D</c> reads the opened <c>C</c> itself, inside <c>L</c>.
    /// <paramref name="row"/> is <c>Q</c>'s output row.
    /// </summary>
    internal static string Clean(string row) => $$"""
        Apply(f) = 0
        Q(q) = {
          L(z) = {
            open T.U
            T = {
              public U = {
                public C = 1
                z + q
              }
            }
            public B = P.X
            public D = C + 0
            B + C
          }
          P(p) = {
            public X = Q.L.Apply
            X
          }
          {{row}}
        }
        Q(5)

        """;

    /// <summary>
    /// The healthy classification. <c>P.X</c> requires <c>Q</c>'s <c>q</c> only. <c>L</c>'s <c>z</c> is on no level of its
    /// chain, so the walk's check can never pass from there and charges nothing (Q1), and <c>P</c> has no <c>z</c> of its own.
    /// The accepted controls keep real ownership: <c>L.D</c> reads the walk from inside <c>L</c> and requires <c>L</c>'s
    /// <c>z</c>, and the walk's member <c>T.U</c> requires both.
    /// <para><c>L.B</c> reads <c>P.X</c>, and required <c>z</c> as well until the check-site rule (owner decision of
    /// 2026-11-29): <c>X</c>'s path <c>Q.L.Apply</c> is written in <c>P</c>, so the walk it reaches is checked where
    /// <c>P</c>'s chain and <c>B</c>'s meet, at <c>Q</c>, where <c>L</c> is on no level. That check can never pass, whoever
    /// reads <c>X</c>, so it is no requirement of a reader inside <c>L</c> either: <c>B</c> requires what <c>X</c> requires.
    /// </para>
    /// </summary>
    [Fact]
    public void AWalkSettledAtItsConsultedLevel_AnswersNoReaderOutsideIt()
    {
        var published = AssertEveryModeIsTheUnsharedSettlement(Clean("P.X"));
        Assert.Empty(published.Diagnostics);
        var root = published.Root;
        AssertRequires(Member(root, "Q", "P", "X"), ("q", 1));
        AssertRequires(Member(root, "Q", "P"), ("q", 0));
        AssertRequires(Member(root, "Q", "L", "B"), ("q", 1));
        AssertRequires(Member(root, "Q", "L", "D"), ("q", 1), ("z", 0));
        AssertRequires(Member(root, "Q", "L", "T", "U"), ("q", 2), ("z", 1));
        AssertRequires(Member(root, "Q", "L", "T", "U", "C"));
    }

    /// <summary>
    /// What the capture position decides at run time, on both engines. Read inside <c>Q</c> and outside <c>L</c>, <c>P.X</c> is
    /// accessible: production refused it with <c>LocalOnlyProperty(X)</c> because of the unreachable <c>z@-1</c>, and so it
    /// refused <c>L(3)</c>, whose <c>B</c> reads <c>P.X</c> inside <c>L</c>'s activation. The real requirement still refuses:
    /// <c>L.D</c>, which reads the walk itself, read without an activation of <c>L</c> is <c>LocalOnlyProperty(D)</c>.
    /// <c>L.B</c> was refused at <c>B</c> until the check-site rule; it reads <c>P.X</c>, which is <c>0</c> from everywhere
    /// in <c>Q</c>, and nothing it evaluates reads <c>z</c>. Written in <c>Q</c> outside <c>L</c>, <c>L.D</c> can never
    /// pass: since the owner decision of 2026-12-09 (Option B) it is refused before the program runs, not where the
    /// evaluator checks it.
    /// </summary>
    [Theory]
    [InlineData("P.X", "0")]
    [InlineData("L(3)", "1")]
    [InlineData("P.X + L(3)", "1")]
    [InlineData("L.B", "0")]
    [InlineData("L.D", "refused before running at D")]
    public async Task TheReachableCapture_DecidesEveryRead_OnBothEngines(string row, string expected)
    {
        foreach (var result in await BothEngines(Clean(row)))
            Assert.Equal(expected, Outcome(result));
    }

    // ── A reader inside the consulted level that re-enters it by name ───────

    /// <summary>
    /// THE RE-ENTRY SHAPE (2026-12-01). <c>L(z)</c> opens <c>T.U</c>, and <c>U</c>, declared in <c>L</c>'s own member
    /// <c>T</c>, reads <c>z</c> by its bare name. <c>B</c>, inside <c>L</c>, selects <c>L</c>'s member <c>D</c> through
    /// <c>L</c>'s name, and <c>D</c> reads <c>C</c> through the open. <paramref name="reader"/> follows <c>L</c>: a reader of
    /// <c>L.D</c> outside <c>L</c> and the program's output. LF lines and a final LF.
    /// </summary>
    internal static string Reentry(string reader) => $$"""
        Apply(f) = 0
        L(z) = {
          open T.U
          T = { public U = { public C = 1
            z } }
          public D = C + 0
          public B = L.D
          B
        }
        {{reader}}

        """;

    /// <summary>
    /// The re-entry shapes: the outside reader written in an output row's block (the frontend fuzz seed
    /// <c>px_consulted_level_reentry</c>, <see cref="FrontEndCaptureOwnerDepthInvariantTests"/>) or as a member of a sibling,
    /// the inside reader written in a call argument's block, and the whole shape nested one level deeper, with a reader
    /// below the consulted level and an outside reader below the sibling.
    /// </summary>
    internal static string ReentryShape(string shape) => shape switch
    {
        "row reader" => Reentry("{ public X = Apply(L.D)\n  X }.X"),
        "property reader" => Reentry("P(p) = {\n  public X = L.D\n  p\n}\nL(1)"),
        "argument-held inside reader" => """
            Apply(f) = 0
            L(z) = {
              open T.U
              T = { public U = { public C = 1
                z } }
              public D = C + 0
              public B = Apply({ public K = L.D
                K })
              B
            }
            P(p) = {
              public X = L.D
              p
            }
            L(1)

            """,
        "deeper levels" => """
            M(m) = {
              L(z) = {
                open T.U
                T = { public U = { public C = 1
                  z + m } }
                public D = C + 0
                N(w) = {
                  public B = M.L.D + w
                  w
                }
                N(2)
              }
              P(p) = {
                R(r) = {
                  public X = M.L.D + r
                  r
                }
                R(p)
              }
              L(1) + P(3)
            }
            M(4)

            """,
        _ => throw new ArgumentOutOfRangeException(nameof(shape), shape, null),
    };

    /// <summary>
    /// THE LANDING IS STILL LOAD-BEARING. The reader inside <c>L</c> selects <c>D</c> through <c>L</c>'s name, so <c>D</c>'s
    /// seed is anchored from the parent of its declaring namespace, at <c>L</c>'s parent, and checked where <c>L</c>'s scope
    /// and the reader's chain meet, at <c>L</c> itself: a settlement keyed ABOVE the consulted level whose site is that level.
    /// <c>D</c>'s <c>C</c> consults <c>L</c>'s opens, and the walk of <c>T.U</c> is settled at <c>L</c>. <c>U</c> is anchored
    /// at <c>L</c>, which declares <c>T</c>. Searching outward from this anchor binds the bare <c>z</c> to <c>L</c>'s
    /// parameter without recording a site lookup (<c>SummaryScope.ResolveRequirements</c>). Only the landing records that the
    /// settlement holds only on chains through <c>L</c>, and its absence record is empty. Without the landing the share keeps
    /// it for every site. A reader outside <c>L</c> selects <c>D</c> under the same key, checked from <c>L</c>'s parent: the
    /// key's own level, where an absence test examines no level. On a scratch build without the landing that reader took the
    /// settlement and published <c>z@-1</c> in production and ExactBoundOwners for every shape here, where the unshared
    /// settlement charges it nothing of <c>L</c> (Q1). A distinct, reachable owner still counts: the deeper reader keeps
    /// <c>m</c> of <c>M</c>. Without the landing, variants of these shapes still agreed in production where an outside
    /// reader was settled before the inside one, where the bound owners differ, or where the inside settlement's absence
    /// record was past its limit, which answers its own site alone. The re-entry family's absence series
    /// (<see cref="ConsultedLevelReentryFamilyTests"/>) starts at the deeper shape, verbatim, and grows its absence record
    /// to that limit and one entry past it.
    /// </summary>
    [Theory]
    [InlineData("row reader")]
    [InlineData("property reader")]
    [InlineData("argument-held inside reader")]
    [InlineData("deeper levels")]
    public void AReaderThatReentersTheConsultedLevel_SharesNoSettlementWithAReaderOutsideIt(string shape)
    {
        var published = AssertEveryModeIsTheUnsharedSettlement(ReentryShape(shape));
        // The outside reader's read of D, written outside L, can never pass: since the owner decision of 2026-12-09
        // (Option B) every shape is refused before it runs, at that read, and publishes the classification below all the same.
        var read = shape switch
        {
            "row reader" => "[10:20, 10:23)",
            "property reader" => "[11:14, 11:17)",
            "argument-held inside reader" => "[12:14, 12:17)",
            _ => "[15:18, 15:23)",
        };
        var refusal = Assert.Single(published.Diagnostics);
        Assert.True(SourceProvenance.IsNeverPassingRead(refusal), refusal.Message);
        Assert.Equal(read, refusal.Span.ToString());
        Assert.StartsWith("Property 'D' on ", refusal.Message, StringComparison.Ordinal);
        var root = published.Root;
        switch (shape)
        {
            case "row reader":
                AssertRequires(Member(root, "L", "D"), ("z", 0));
                AssertRequires(Member(root, "L", "B"), ("z", 0));
                AssertRequires(Declared(root, "X"));
                break;
            case "property reader":
                AssertRequires(Member(root, "L", "B"), ("z", 0));
                AssertRequires(Member(root, "P", "X"));
                break;
            case "argument-held inside reader":
                AssertRequires(Declared(root, "K"), ("z", 2));
                AssertRequires(Member(root, "P", "X"));
                break;
            default:
                AssertRequires(Member(root, "M", "L", "N", "B"), ("m", 2), ("w", 0), ("z", 1));
                AssertRequires(Member(root, "M", "P", "R", "X"), ("m", 2), ("r", 0));
                break;
        }
    }

    /// <summary>
    /// What the outside reader's capture decides on both engines. <c>X</c> passes <c>L.D</c> to <c>Apply</c>, which never
    /// demands it: no access check is made and <c>X</c> is <c>0</c>, also beside <c>L(1)</c>, whose <c>B</c> reads <c>D</c>
    /// inside <c>L</c>'s activation. Demanding <c>L.D</c> from outside <c>L</c> is refused where the evaluator checks it, at
    /// <c>D</c>, and <c>L.B</c> read without an activation of <c>L</c> is refused at <c>B</c>. Without the landing, the
    /// unreachable <c>z@-1</c> refused the first three rows at <c>X</c>. Since the owner decision of 2026-12-09
    /// (Option B) each of those reads, written at the root outside <c>L</c>, can never pass and is refused before the
    /// program runs, demanded or not: the first two rows gave <c>0</c> and <c>1</c> until then, the third and the last
    /// were the evaluator's refusals. Only <c>L(1)</c> runs.
    /// </summary>
    [Theory]
    [InlineData("{ public X = Apply(L.D)\n  X }.X", "refused before running at D")]
    [InlineData("L(1) + { public X = Apply(L.D)\n  X }.X", "refused before running at D")]
    [InlineData("{ public X = L.D\n  X }.X", "refused before running at D")]
    [InlineData("L(1)", "1")]
    [InlineData("L.B", "refused before running at B")]
    public async Task AReaderOutsideTheReenteredLevel_IsRefusedOnlyWhereItsPathIsChecked_OnBothEngines(string reader, string expected)
    {
        foreach (var result in await BothEngines(Reentry(reader)))
            Assert.Equal(expected, Outcome(result));
    }

    // ── Work, cancellation and retention ────────────────────────────────────

    /// <summary>
    /// Production still reuses settlements within the share's capacity and charges fewer frames for these inputs than
    /// the unshared settlement. Every frame costs one unit on the static ledger (<c>ExposureSettlementFrameChargeTests</c>).
    /// </summary>
    [Fact]
    public void TheInputs_ReuseBoundedSettlements_AndChargeFewerFramesThanUnshared()
    {
        foreach (var source in new[] { Clean("P.X + L(3)"), FuzzInput })
        {
            var production = Parse(source, Mode.Footprint).Observations;
            var exact = Parse(source, Mode.ExactBoundOwners).Observations;
            var unshared = Parse(source, Mode.Unshared).Observations;
            Assert.True(production.SettlementShareHits > 0);
            Assert.True(production.SettlementShareStores > 0);
            Assert.InRange(production.SettlementShareRetainedWeight, 1L, PropertyExposureResolver.SettlementShare.DefaultCapacity);
            Assert.InRange(production.RequiredAncestorSettlementFrames, 1L, unshared.RequiredAncestorSettlementFrames - 1);
            Assert.InRange(exact.RequiredAncestorSettlementFrames, 1L, unshared.RequiredAncestorSettlementFrames);
            Assert.Equal(0L, unshared.SettlementShareHits);
        }
    }

    /// <summary>
    /// Cancellation at the first, middle or last settlement checkpoint surfaces with its token. A fresh parse does the
    /// same work and publishes the same reachable metadata as the uninterrupted parse.
    /// </summary>
    [Fact]
    public void Cancellation_AtSettlementCheckpoints_AllowsAFreshParseWithReachableCaptures()
    {
        var source = Clean("P.X + L(3)");
        var expected = Parse(source, Mode.Footprint);
        var frames = expected.Observations.CancellationCheckpointsOf(FrontEndCancellationCheckpoint.ExposureSettlementFrame);
        Assert.True(frames > 2);
        foreach (var ordinal in new[] { 1, frames / 2, frames })
        {
            using var cancellation = new CancellationTokenSource();
            var observations = new FrontEndTraversalObservations
            {
                CheckpointReached = (kind, reached) =>
                {
                    if (kind == FrontEndCancellationCheckpoint.ExposureSettlementFrame && reached == ordinal)
                        cancellation.Cancel();
                },
            };
            var error = Assert.Throws<OperationCanceledException>(() => Parser.ParseObserved(
                source, new RunOptions { SourceProcessingCancellationToken = cancellation.Token }, observations));
            Assert.Equal(cancellation.Token, error.CancellationToken);
            Assert.Equal(ordinal, observations.CancellationCheckpointsOf(FrontEndCancellationCheckpoint.ExposureSettlementFrame));

            var again = Parse(source, Mode.Footprint);
            Assert.Equal(expected.Diagnostics, again.Diagnostics);
            Assert.Equal(expected.Metadata, again.Metadata);
            Assert.Empty(ExposureCensus.CensusRunner.UnsuppliedRequirements(again.Root));
            Assert.Equal(expected.Observations.RequiredAncestorSettlementFrames, again.Observations.RequiredAncestorSettlementFrames);
        }
    }
}
