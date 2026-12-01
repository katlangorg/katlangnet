namespace KatLang.Tests;

/// <summary>
/// Unresolved-name typo diagnostics for inferred implicit parameters.
///
/// <para>KatLang promotes unresolved identifiers to implicit parameters by
/// design, which used to erase the misspelled name from eventual
/// zero-argument/arity diagnostics ("Property 'Use' expects 1 parameter..."
/// with no trace of the typo that created the parameter). The detector now
/// records diagnostic-only <see cref="ImplicitParameterProvenance"/> — the
/// unresolved name, its first semantic source occurrence, and a conservative
/// near-miss suggestion computed against the SAME ownership-first lookup scope
/// the promotion decision used — and the evaluator's arity/unresolved-parameter
/// errors carry it through to rendering.</para>
///
/// <para>Everything here is diagnostic-only: these tests also pin that
/// resolution, inference (names, counts, order), and evaluation results are
/// UNCHANGED — a near-miss candidate never wins resolution.</para>
/// </summary>
public class ImplicitParameterDiagnosticsTests
{
    private static Expr Program(string source)
        => new Expr.AlgorithmExpr(SourceProvenance.ParseValid(source).Root);

    private static EvalError Innermost(EvalError error)
    {
        while (error is EvalError.WithContext context)
            error = context.Inner;

        return error;
    }

    /// <summary>
    /// Fails the source under BOTH plain and counted evaluation, requires one
    /// shared rendered message (plain/counted diagnostic parity), and returns
    /// the plain error for structured assertions.
    /// </summary>
    private static (string Message, EvalError PlainError) FailWithParity(string source)
    {
        var program = Program(source);

        var plain = Evaluator.Run(program);
        Assert.True(plain.IsError, $"expected plain evaluation failure for: {source}");

        var counted = Evaluator.RunCounted(program);
        Assert.True(counted.IsError, $"expected counted evaluation failure for: {source}");

        var plainMessage = KatLangError.FromEvalError(plain.Error).Message;
        var countedMessage = KatLangError.FromEvalError(counted.Error).Message;
        Assert.Equal(plainMessage, countedMessage);

        return (plainMessage, plain.Error);
    }

    private static ImplicitParameterProvenance SingleNote(EvalError error)
    {
        var notes = Innermost(error) switch
        {
            EvalError.UnresolvedImplicitParams unresolved => unresolved.InferredImplicitParameters,
            EvalError.ArityMismatch arity => arity.InferredImplicitParameters,
            var other => throw new Xunit.Sdk.XunitException(
                $"expected an arity/unresolved-implicit-params error, got {other.GetType().Name}"),
        };

        Assert.NotNull(notes);
        return Assert.Single(notes);
    }

    // ── 1. Structural/public property typo ─────────────────────────────────

    [Fact]
    public void StructuralPropertyTypo_SuggestsMemberName()
    {
        var (message, error) = FailWithParity(
            """
            M = { public Value = 42 }
            M.Valeu
            """);

        var unresolved = Assert.IsType<EvalError.UnresolvedImplicitParams>(Innermost(error));
        Assert.Equal(["Valeu"], unresolved.ParamNames);

        var note = SingleNote(error);
        Assert.Equal("Valeu", note.Name);
        // A receiver-member suggestion is spelled with its receiver.
        Assert.Equal("M.Value", note.SuggestedName);
        Assert.NotNull(note.Span);
        Assert.Equal(2, Assert.NotNull(note.Span).Start.Line);

        Assert.Contains("'Valeu'", message, StringComparison.Ordinal);
        Assert.Contains("Did you mean 'M.Value'?", message, StringComparison.Ordinal);
    }

    // ── 2. Math member typo ────────────────────────────────────────────────

    [Fact]
    public void MathMemberTypo_SuggestsMathMember()
    {
        var (message, error) = FailWithParity("Math.Pie");

        var note = SingleNote(error);
        Assert.Equal("Pie", note.Name);
        Assert.Equal("Math.Pi", note.SuggestedName);
        // The occurrence is the member identifier to the right of the dot.
        Assert.NotNull(note.Span);
        Assert.Equal(1, Assert.NotNull(note.Span).Start.Line);
        Assert.Equal(6, Assert.NotNull(note.Span).Start.Column);

        Assert.Contains("Did you mean 'Math.Pi'?", message, StringComparison.Ordinal);
    }

    // ── 3. Lexical dot-call fallback typo ──────────────────────────────────

    [Fact]
    public void BuiltinDotCallFallbackTypo_SuggestsBuiltinName()
    {
        var (message, error) = FailWithParity("range(1,5).fitler({x > 2})");

        var note = SingleNote(error);
        Assert.Equal("fitler", note.Name);
        Assert.Equal("filter", note.SuggestedName);

        Assert.Contains("Did you mean 'filter'?", message, StringComparison.Ordinal);
    }

    // ── 4. Case typo ───────────────────────────────────────────────────────

    [Fact]
    public void CaseTypo_SuggestsCaseCorrectedVisibleName()
    {
        var (message, error) = FailWithParity(
            """
            S = (1, 2, 3)
            S.Count
            """);

        var note = SingleNote(error);
        Assert.Equal("Count", note.Name);
        Assert.Equal("count", note.SuggestedName);

        Assert.Contains("Did you mean 'count'?", message, StringComparison.Ordinal);
    }

    // ── 5. Nested/open case: provenance survives to the eventual arity error ─

    private const string NestedOpenTypoSource =
        """
        Lib = { public Value = 42 }

        Use = {
          open Lib
          Valeu
        }

        Use
        """;

    [Fact]
    public void NestedOpenTypo_ArityErrorCarriesProvenanceAndSuggestion()
    {
        var (message, error) = FailWithParity(NestedOpenTypoSource);

        // The structured error is still the ordinary property arity mismatch —
        // enriched with provenance, not replaced by a new error kind.
        var contextual = Assert.IsType<EvalError.WithContext>(error);
        var propertyContext = Assert.IsType<PropertyEvaluationContext>(contextual.ErrorContext);
        Assert.Equal("Use", propertyContext.PropertyName);
        var arity = Assert.IsType<EvalError.ArityMismatch>(contextual.Inner);
        Assert.Equal(1, arity.Expected);
        Assert.Equal(0, arity.Actual);

        var note = SingleNote(error);
        Assert.Equal("Valeu", note.Name);
        Assert.Equal("Value", note.SuggestedName);
        Assert.NotNull(note.Span);
        Assert.Equal(5, Assert.NotNull(note.Span).Start.Line);
        Assert.Equal(3, Assert.NotNull(note.Span).Start.Column);

        Assert.Equal(
            "Property 'Use' expects 1 parameter, but was called with 0 arguments.\n"
            + "An implicit parameter 'Valeu' was inferred at [5:3].\n"
            + "Did you mean 'Value'?",
            message);
    }

    [Fact]
    public async Task NestedOpenTypo_AsyncEngineMessageMatchesSync()
    {
        var syncFailure = Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run(NestedOpenTypoSource));
        var asyncFailure = Assert.IsType<RunResult.EvalFailure>(await KatLangEngine.RunAsync(NestedOpenTypoSource));

        var syncError = Assert.Single(syncFailure.Errors);
        var asyncError = Assert.Single(asyncFailure.Errors);
        Assert.Equal(syncError.Message, asyncError.Message);
        Assert.Contains("An implicit parameter 'Valeu' was inferred at [5:3].", syncError.Message, StringComparison.Ordinal);
    }

    [Fact]
    public async Task LoadedModuleOpen_CarriesEligibleSuggestion()
    {
        const string url = "https://katlang.org/diagnostic-lib.kat";
        var parsed = await Parser.ParseAsync(
            $"open '{url}'\nValeu",
            new RunOptions
            {
                DownloadCode = (requested, _) => requested == url
                    ? ValueTask.FromResult("public Value = 42")
                    : ValueTask.FromException<string>(new InvalidOperationException("unexpected URL")),
            });

        Assert.False(parsed.HasErrors, string.Join(Environment.NewLine, parsed.Diagnostics.Select(static d => d.Message)));
        var result = Evaluator.Run(new Expr.AlgorithmExpr(parsed.Root));
        Assert.True(result.IsError);
        Assert.Equal("Value", SingleNote(result.Error).SuggestedName);
        Assert.Contains("Did you mean 'Value'?", KatLangError.FromEvalError(result.Error).Message, StringComparison.Ordinal);
    }

    [Fact]
    public void StandaloneParameterDetectorPath_FinalizesSuggestionEligibility()
    {
        // ParameterDetector.Detect is a standalone single-pass entry point
        // (internal since v0.8.187, reachable here through friend access). A
        // caller may evaluate its returned AST directly, without the full
        // pipeline's later PropertyExposureResolver; suggestions must agree
        // with the exposure values that direct evaluation actually observes.
        var syntax = Parser.ParseSyntax(
            """
            M = { public Value = 42 }
            M.Valeu
            """);
        Assert.False(syntax.HasErrors);

        var detected = ParameterDetector.Detect(syntax.Root);
        Assert.Empty(detected.Diagnostics);

        var result = Evaluator.Run(new Expr.AlgorithmExpr(detected.Root));
        Assert.True(result.IsError);
        Assert.Equal("M.Value", SingleNote(result.Error).SuggestedName);
        Assert.Contains(
            "Did you mean 'M.Value'?",
            KatLangError.FromEvalError(result.Error).Message,
            StringComparison.Ordinal);
    }

    // ── 6. Genuine intentional implicit parameters: no misleading suggestion ─

    [Fact]
    public void IntentionalImplicitParameters_NoNearMatch_EmitsNoSuggestion()
    {
        var (message, error) = FailWithParity("myAlpha + myBeta");

        var unresolved = Assert.IsType<EvalError.UnresolvedImplicitParams>(Innermost(error));
        Assert.Equal(["myAlpha", "myBeta"], unresolved.ParamNames);
        Assert.NotNull(unresolved.InferredImplicitParameters);
        Assert.All(unresolved.InferredImplicitParameters!, note => Assert.Null(note.SuggestedName));

        Assert.DoesNotContain("Did you mean", message, StringComparison.Ordinal);
    }

    [Fact]
    public void IntentionalZeroArgPropertyAccess_NoteIdentifiesOriginWithoutSuggestion()
    {
        var (message, error) = FailWithParity(
            """
            A = myInput
            A
            """);

        var note = SingleNote(error);
        Assert.Equal("myInput", note.Name);
        Assert.Null(note.SuggestedName);

        Assert.Equal(
            "Property 'A' expects 1 parameter, but was called with 0 arguments.\n"
            + "An implicit parameter 'myInput' was inferred at [1:5].",
            message);
    }

    // ── 7. Ambiguous/equally-close candidates: no arbitrary suggestion ─────

    [Fact]
    public void EquallyCloseCandidates_EmitNoSuggestion()
    {
        var (message, error) = FailWithParity(
            """
            Vault1 = 1
            Vault2 = 2
            Vault9
            """);

        var note = SingleNote(error);
        Assert.Equal("Vault9", note.Name);
        Assert.Null(note.SuggestedName);
        Assert.DoesNotContain("Did you mean", message, StringComparison.Ordinal);
    }

    // ── 8. Explicit parameter lists stay closed with their precise diagnostic ─

    [Fact]
    public void ExplicitParameterList_KeepsPreciseUndeclaredIdentifierDiagnostic()
    {
        var diagnostics = SourceProvenance.ExpectFrontEndError("F(alpha) = alfa + 1\nF(1)");

        var diagnostic = Assert.Single(diagnostics, d => d.Severity == DiagnosticSeverity.Error);
        Assert.Contains(
            "Identifier 'alfa' is used in an explicitly parameterized algorithm, but it is not declared in the parameter list.",
            diagnostic.Message,
            StringComparison.Ordinal);
        Assert.Equal(1, Assert.NotNull(diagnostic.Span).Start.Line);
        Assert.Equal(12, Assert.NotNull(diagnostic.Span).Start.Column);
        Assert.DoesNotContain("Did you mean", diagnostic.Message, StringComparison.Ordinal);
    }

    [Fact]
    public void ConditionalBranch_RemainsClosedAndDoesNotInferTypoParameter()
    {
        // A clause branch infers nothing. `Math` is statically known and lacks `Pie`, so
        // `Math.Pie` is certainly the call `Pie(Math)`, and the branch checks that fallback name
        // exactly like a closed explicit list does (Q-75 F-A): the typo is the front end's error
        // at the member token, offering the receiver's near member — never an inferred
        // parameter, and never left to fail only when the branch is selected.
        var parsed = Parser.Parse(
            """
            F(0) = Math.Pie
            F(x) = x
            F(0)
            """);

        var diagnostic = Assert.Single(parsed.Diagnostics);
        Assert.Equal(DiagnosticCode.UndeclaredIdentifier, diagnostic.Code);
        Assert.Equal(new SourceSpan(1, 13, 1, 16), diagnostic.Span);
        Assert.StartsWith(
            "Property 'Pie' was not found on `Math`, so `Math.Pie` is the call `Pie(Math)`; 'Pie' is not declared in the "
            + "pattern of conditional branch 'F' or otherwise visible here.",
            diagnostic.Message,
            StringComparison.Ordinal);
        Assert.EndsWith("Did you mean 'Math.Pi'?", diagnostic.Message, StringComparison.Ordinal);

        var conditional = Assert.IsType<Algorithm.Conditional>(Assert.Single(parsed.Root.Properties).Value);
        Assert.All(conditional.Branches, branch => Assert.Empty(branch.Body.Parameters));
    }

    // ── 9. Dot candidates follow real member/fallback visibility rules ─────

    [Fact]
    public void DotMemberSuggestion_ReachesPrivateStructuralMember()
    {
        // Structural dot access deliberately ignores publicness, so a private
        // member is a legitimate dot-member candidate.
        var (message, error) = FailWithParity(
            """
            M = { Value = 42 }
            M.Valeu
            """);

        Assert.Equal("M.Value", SingleNote(error).SuggestedName);
        Assert.Contains("Did you mean 'M.Value'?", message, StringComparison.Ordinal);
    }

    [Fact]
    public void BareNameSuggestion_RespectsOpenVisibility()
    {
        // `open` exposes only public members: the private `Value` is NOT
        // visible in `Use`, so it must not be suggested for the bare `Valeu` —
        // but the provenance note itself still identifies the origin.
        var (message, error) = FailWithParity(
            """
            Lib = { Value = 42 }
            Use = {
              open Lib
              Valeu
            }
            Use
            """);

        var note = SingleNote(error);
        Assert.Equal("Valeu", note.Name);
        Assert.Null(note.SuggestedName);
        Assert.Contains("An implicit parameter 'Valeu' was inferred at [4:3].", message, StringComparison.Ordinal);
        Assert.DoesNotContain("Did you mean", message, StringComparison.Ordinal);
    }

    [Fact]
    public void CandidateBudgetExceeded_ConservativelyEmitsNoSuggestion()
    {
        var definitions = string.Join(
            '\n',
            Enumerable.Range(0, 513).Select(static index => $"Candidate{index} = {index}"));
        var (message, error) = FailWithParity($"{definitions}\nCanddate0");

        Assert.Null(SingleNote(error).SuggestedName);
        Assert.DoesNotContain("Did you mean", message, StringComparison.Ordinal);
    }

    // ── Mutation-campaign 2026-08-22: candidate-collection budget/dedup gaps ──
    // These pin the candidate collection's CONSERVATIVE contract, which the
    // pre-campaign suite left unobserved: three surviving mutants (Stryker
    // 978/991/1009) changed candidate-collection outcomes without failing a test.
    // (Since the receiver-aware member policy, a receiver that declares members
    // never runs the lexical sweep, so the direct contract is pinned on the
    // capture itself and the source-level budget pins use a MEMBERLESS receiver.)

    /// <summary>
    /// Budget exhaustion is a hard capture FAILURE, never an empty success: a
    /// capture that reported the overflow as a context without the scope's names
    /// would let the bound parameter names it already holds keep suggesting past
    /// the work bound — so an over-budget scope captures NO context even when a
    /// bound name is the closest match.
    /// </summary>
    [Fact]
    public void LexicalCandidateCapture_ReportsBudgetExhaustionAsNoContext()
    {
        var definitions = string.Join(
            '\n',
            Enumerable.Range(0, 513).Select(static index => $"Candidate{index} = {index}"));
        var scope = ElaboratedScopeLookup.CreateScope(SourceProvenance.ParseValid($"{definitions}\n1").Root);
        var bound = ParameterOwnership.Empty.Extend(scope, ["Alpha"]);

        Assert.Null(new SuggestionContexts().Capture("Alpah", scope, bound, receiver: null));

        var smallScope = ElaboratedScopeLookup.CreateScope(SourceProvenance.ParseValid("Alpha = 1\nBeta = 2\n1").Root);
        var query = Assert.IsType<LexicalSuggestionQuery>(
            new SuggestionContexts().Capture("Alpah", smallScope, ParameterOwnership.Empty, receiver: null));
        Assert.Contains("Alpha", query.Candidates.Names);
        Assert.Contains("Beta", query.Candidates.Names);
        Assert.Equal("Alpha", query.Evaluate()?.EligibleName);
    }

    /// <summary>
    /// A memberless receiver's dotted name is necessarily an extension call, so
    /// it is answered lexically and the lexical budget applies to it exactly as
    /// to a bare name: exhaustion suppresses the suggestion entirely.
    /// </summary>
    [Fact]
    public void MemberlessReceiver_LexicalCandidateBudgetExceeded_ConservativelyEmitsNoSuggestion()
    {
        var definitions = string.Join(
            '\n',
            Enumerable.Range(0, 513).Select(static index => $"Candidate{index} = {index}"));
        var (message, error) = FailWithParity($"{definitions}\nN = 5\nN.Canddate0");

        var note = SingleNote(error);
        Assert.NotNull(note.DotMemberOrigin);
        Assert.Null(note.SuggestedName);
        Assert.DoesNotContain("Did you mean", message, StringComparison.Ordinal);
    }

    /// <summary>
    /// A receiver that declares members answers an apparent member access from
    /// its OWN surface, so the lexical candidate count — 513 root properties
    /// here — is irrelevant to the member suggestion.
    /// </summary>
    [Fact]
    public void MemberBearingReceiver_SuggestsItsMemberRegardlessOfLexicalCandidateCount()
    {
        var definitions = string.Join(
            '\n',
            Enumerable.Range(0, 513).Select(static index => $"Candidate{index} = {index}"));
        var (message, error) = FailWithParity(
            $"{definitions}\nM = {{ public Value = 42 }}\nM.Valeu");

        Assert.Equal("M.Value", SingleNote(error).SuggestedName);
        Assert.Contains("Did you mean 'M.Value'?", message, StringComparison.Ordinal);
    }

    /// <summary>
    /// The same when the lexical sweep would have overflowed on an OPENED
    /// target's public properties rather than direct lexical ones.
    /// </summary>
    [Fact]
    public void MemberBearingReceiver_SuggestsItsMemberRegardlessOfOpenedCandidateCount()
    {
        var members = string.Join(
            '\n',
            Enumerable.Range(0, 513).Select(static index => $"  public Opened{index} = {index}"));
        var (message, error) = FailWithParity(
            $"open Lib\nLib = {{\n{members}\n}}\nM = {{ public Value = 42 }}\nM.Valeu");

        Assert.Equal("M.Value", SingleNote(error).SuggestedName);
        Assert.Contains("Did you mean 'M.Value'?", message, StringComparison.Ordinal);
    }

    /// <summary>
    /// The member surface has its own work bound: past 512 declared members no
    /// member suggestion is attempted — and no lexical name (the one-edit-away
    /// root property here) is offered in its place.
    /// </summary>
    [Fact]
    public void MemberSurfaceBudgetExceeded_ConservativelyEmitsNoSuggestion()
    {
        var members = string.Join(
            '\n',
            Enumerable.Range(0, 513).Select(static index => $"  public Member{index} = {index}"));
        var (message, error) = FailWithParity(
            $"Big = {{\n{members}\n}}\nMembre0 = 1\nBig.Membr0");

        var note = SingleNote(error);
        Assert.NotNull(note.DotMemberOrigin);
        Assert.Null(note.SuggestedName);
        Assert.DoesNotContain("Did you mean", message, StringComparison.Ordinal);
    }

    /// <summary>
    /// A name visible at TWO scope levels is collected once; the repeat sighting is
    /// an ordinary skip, NOT budget exhaustion. A mutant that reports the duplicate
    /// as a collection failure silently suppresses every suggestion in any program
    /// where a name is shadowed — the common case this test pins.
    /// </summary>
    [Fact]
    public void NameVisibleAtTwoScopeLevels_StillYieldsSuggestion()
    {
        var (message, error) = FailWithParity(
            """
            Value = 1
            Wrapper = {
              Value = 2
              Valeu
            }
            Wrapper
            """);

        Assert.Equal("Value", SingleNote(error).SuggestedName);
        Assert.Contains("Did you mean 'Value'?", message, StringComparison.Ordinal);
    }

    [Fact]
    public void BareNameSuggestion_SuppressesAmbiguousOpenedCandidate()
    {
        // Correcting Valeu to Value would not resolve: the authoritative
        // ownership-first lookup returns both open providers, so the written
        // name is the front end's AmbiguousOpen (Q-29 A-U). A diagnostic must
        // not present it confidently.
        var (message, error) = FailWithParity(
            """
            A = { public Value = 1 }
            B = { public Value = 2 }
            Use = {
              open A, B
              Valeu
            }
            Use
            """);

        Assert.Null(SingleNote(error).SuggestedName);
        Assert.DoesNotContain("Did you mean", message, StringComparison.Ordinal);

        var corrected = SourceProvenance.ExpectFrontEndError(
            """
            A = { public Value = 1 }
            B = { public Value = 2 }
            Use = {
              open A, B
              Value
            }
            Use
            """);
        Assert.Equal(DiagnosticCode.AmbiguousOpen, Assert.Single(corrected).Code);
    }

    [Fact]
    public void CapturedNameCandidate_IsSuggestedOverAnAmbiguousOpenOfTheSameName()
    {
        // `Value` is bound by an enclosing scope, and the owner walk reaches that
        // binding before any open is consulted — so the corrected spelling really
        // does resolve, to the parameter, and suggesting it is right. (The two
        // ambiguous providers would decide the name only if nothing owned it.) `Use` is
        // read in a FORMULA: a lone row `Use` would be bare forwarding (FWD-02), which no
        // binding named `Valeu` can supply — a front-end rejection, not this diagnostic.
        var (message, error) = FailWithParity(
            """
            A = { public Value = 1 }
            B = { public Value = 2 }
            Outer(Value) = {
              Use = {
                open A, B
                Valeu
              }
              Use + 0
            }
            Outer(9)
            """);

        Assert.Equal("Value", SingleNote(error).SuggestedName);
        Assert.Contains("Did you mean 'Value'?", message, StringComparison.Ordinal);

        // `Use + 0` is a formula read that Outer's closed list cannot supply, so the message first
        // explains the zero arguments; the genuine one-edit correction stays beside it as secondary
        // guidance (an adjacent transposition of the missing name).
        Assert.Equal(
            "while evaluating call to Outer: Property 'Use' expects 1 parameter, but was called with 0 arguments.\n"
            + "Reading 'Use' here supplies no arguments. There is no parameter named 'Valeu' in scope to pass to it. "
            + "Call 'Use' explicitly with the values you want to pass.\n"
            + "An implicit parameter 'Valeu' was inferred at [6:5].\n"
            + "Did you mean 'Value'?",
            message);

        // The suggestion is actionable: the corrected program evaluates, and it
        // reads the parameter rather than either opened provider.
        var corrected = SourceProvenance.ParseValid(
            """
            A = { public Value = 1 }
            B = { public Value = 2 }
            Outer(Value) = {
              Use = {
                open A, B
                Value
              }
              Use
            }
            Outer(9)
            """).Evaluate();
        Assert.False(corrected.IsError);
        Assert.Equal([9m], corrected.Value.ToAtoms());
    }

    [Fact]
    public void UnownedAmbiguousOpenName_IsStillNotSuggested()
    {
        // The control the case above no longer exercises: with NO enclosing
        // binding of the name, the two providers really are ambiguous, so the
        // corrected spelling would not resolve and must not be offered.
        var (message, error) = FailWithParity(
            """
            Outer(seed) = {
              A = { public Value = 1 }
              B = { public Value = 2 }
              Use = {
                open A, B
                Valeu + seed
              }
              Use + 0
            }
            Outer(9)
            """);

        Assert.Null(SingleNote(error).SuggestedName);
        Assert.DoesNotContain("Did you mean", message, StringComparison.Ordinal);

        var corrected = SourceProvenance.ExpectFrontEndError(
            "Outer(seed) = { A = { public Value = 1 }\nB = { public Value = 2 }\nUse = { open A, B\nValue + seed }\nUse }\nOuter(9)");
        Assert.Equal(DiagnosticCode.AmbiguousOpen, Assert.Single(corrected).Code);
    }

    [Fact]
    public void BareNameSuggestion_OffersMemberThatIsLocalOnlyButAccessible()
    {
        // Value captures Outer's seed and is local-only, but `Use` sits inside `Outer`,
        // whose activation binds `seed`: `open Lib` provides Value there, the corrected
        // program works, and the near-miss is offered. (K1-08, September 2026: the
        // earlier pin vetoed this suggestion because local-only members were hidden
        // from `open` everywhere.)
        var (message, error) = FailWithParity(
            """
            Outer(seed) = {
              Lib = { public Value = seed }
              Use = {
                open Lib
                Valeu
              }
              Use + 0
            }
            Outer(1)
            """);

        Assert.Equal("Value", SingleNote(error).SuggestedName);
        Assert.Contains("Did you mean 'Value'?", message, StringComparison.Ordinal);

        var corrected = SourceProvenance.ParseValid(
            """
            Outer(seed) = {
              Lib = { public Value = seed }
              Use = {
                open Lib
                Value
              }
              Use
            }
            Outer(1)
            """).Evaluate();
        Assert.False(corrected.IsError);
        Assert.Equal(new Result.Atom(1), corrected.Value);
    }

    [Fact]
    public void DotMemberSuggestion_StructuralMemberOutranksEquallyCloseLexicalName()
    {
        // Both candidates are one edit away; an apparent member access on a
        // receiver that declares members is answered from the receiver's own
        // surface, so its member is the suggestion and the lexical near-miss
        // is not offered (see ReceiverAwareMissingMemberDiagnosticsTests).
        var (message, error) = FailWithParity(
            """
            M = { public Valxe = 1 }
            Valye = 2
            M.Value
            """);

        Assert.Equal("M.Valxe", SingleNote(error).SuggestedName);
        Assert.Contains("Did you mean 'M.Valxe'?", message, StringComparison.Ordinal);
    }

    // ── 10. Diagnostics-only: inference and evaluation are unchanged ───────

    [Fact]
    public void SuggestionNeverInfluencesResolution_SuppliedArgumentStillBindsParameter()
    {
        // With an argument supplied, `Valeu` binds that argument — never the
        // near-miss `Value` (42) the diagnostic would have suggested.
        var source =
            """
            Lib = { public Value = 42 }
            Use = {
              open Lib
              Valeu
            }
            Use(5)
            """;

        var provenance = SourceProvenance.ParseValid(source);

        var useProperty = Assert.Single(provenance.Root.Properties, p => p.Name == "Use");
        Assert.Equal(["Valeu"], useProperty.Value.Params);

        var result = provenance.Evaluate();
        Assert.False(result.IsError, $"expected success, got: {(result.IsError ? KatLangError.FromEvalError(result.Error).Message : null)}");
        Assert.Equal(5m, Assert.IsType<Result.Atom>(result.Value).Value);
    }

    [Fact]
    public void InferredSignatureOrderAndCountsAreUnchangedByProvenance()
    {
        // Dot fallback occurrence order (receiver, member, arguments) and the
        // inferred parameter count stay exactly as before; provenance is
        // metadata on the same declarations.
        var provenance = SourceProvenance.ParseValid("K = a.t(b)\n1");

        var kProperty = Assert.Single(provenance.Root.Properties, p => p.Name == "K");
        Assert.Equal(["a", "t", "b"], kProperty.Value.Params);
        Assert.All(
            kProperty.Value.Parameters,
            parameter =>
            {
                Assert.NotNull(parameter.InferredProvenance);
                Assert.Equal(parameter.Name, parameter.InferredProvenance!.Name);
            });
    }

    [Fact]
    public void DiagnosticMetadata_DoesNotExpandPublicAstOrErrorApiOrRecordIdentity()
    {
        var parsed = SourceProvenance.ParseValid("A = typo\n1");
        var algorithm = Assert.Single(parsed.Root.Properties).Value;
        var parameter = Assert.Single(algorithm.Parameters);
        var pattern = Assert.IsType<CaptureParameterPattern>(
            Assert.Single(algorithm.ParameterPatterns));
        Assert.NotNull(parameter.InferredProvenance);
        Assert.NotNull(pattern.InferredProvenance);

        // The public AST identity remains the same three semantic/source
        // fields it had before diagnostic provenance existed.
        Assert.Equal(new ParameterDeclaration("typo"), parameter);
        Assert.Equal(new CaptureParameterPattern("typo"), pattern);

        var provenance = parameter.InferredProvenance!;
        var enrichedError = new EvalError.ArityMismatch(1, 0)
        {
            InferredImplicitParameters = [provenance],
        };
        Assert.Equal(new EvalError.ArityMismatch(1, 0), enrichedError);

        // `with` cloning is common throughout the evaluator/front end; the
        // side metadata follows clones even though equality ignores it.
        Assert.Same(provenance, (parameter with { }).InferredProvenance);
        Assert.Same(provenance, (pattern with { }).InferredProvenance);
        Assert.Same(provenance, Assert.Single((enrichedError with { Span = new SourceSpan(1, 1, 1, 2) }).InferredImplicitParameters!));

        var assembly = typeof(ParameterDeclaration).Assembly;
        Assert.False(assembly.GetType("KatLang.ImplicitParameterProvenance", throwOnError: true)!.IsPublic);
        Assert.DoesNotContain(
            typeof(ParameterDeclaration).GetProperties(System.Reflection.BindingFlags.Instance | System.Reflection.BindingFlags.Public),
            property => property.Name == "InferredProvenance");
        Assert.DoesNotContain(
            typeof(CaptureParameterPattern).GetProperties(System.Reflection.BindingFlags.Instance | System.Reflection.BindingFlags.Public),
            property => property.Name == "InferredProvenance");
        Assert.DoesNotContain(
            typeof(EvalError.ArityMismatch).GetProperties(System.Reflection.BindingFlags.Instance | System.Reflection.BindingFlags.Public),
            property => property.Name == "InferredImplicitParameters");
    }

    // ── Wrong-argument-count calls carry the same provenance ───────────────

    [Fact]
    public void WrongArgumentCountCall_CarriesProvenanceSuggestion()
    {
        var (message, _) = FailWithParity(
            """
            Lib = { public Value = 42 }
            Use = {
              open Lib
              Valeu
            }
            Use(1, 2)
            """);

        Assert.Equal(
            "Callable `Use(Valeu)` expects 1 argument, but was called with 2 arguments.\n"
            + "An implicit parameter 'Valeu' was inferred at [4:3].\n"
            + "Did you mean 'Value'?",
            message);
    }

    [Fact]
    public void WrongArgumentCountCall_WithoutSuggestion_KeepsSignatureMessageClean()
    {
        // The signature already displays the (intentional) inferred parameter
        // names; without a near-miss there is nothing to add.
        var (message, _) = FailWithParity(
            """
            Add = myLeft + myRight
            Add(1)
            """);

        Assert.Equal("Callable `Add(myLeft, myRight)` expects 2 arguments, but was called with 1 argument.", message);
    }

    [Fact]
    public async Task CallbackBindingArity_CarriesProvenanceAcrossSyncCountedAndAsyncTwin()
    {
        var source =
            """
            M = { public Value = 42 }
            F = item + M.Valeu
            map((1, 2), F)
            """;

        var (message, error) = FailWithParity(source);
        var callbackArity = Assert.IsType<EvalError.ArityMismatch>(Innermost(error));
        var callbackTypo = Assert.Single(callbackArity.InferredImplicitParameters!, note => note.Name == "Valeu");
        Assert.Equal("M.Value", callbackTypo.SuggestedName);
        Assert.Contains("Did you mean 'M.Value'?", message, StringComparison.Ordinal);

        var asyncResult = await KatLang.Tests.AsyncEvaluation.AsyncEvaluationHarness.Complete(
            Evaluator.RunCountedAsync(
                Program(source),
                new KatLang.Tests.AsyncEvaluation.PassThroughAsyncZeroArgPropertyResultCache()));
        Assert.True(asyncResult.IsError);
        Assert.Equal(message, KatLangError.FromEvalError(asyncResult.Error).Message);
    }

    [Fact]
    public void LoopStateBindingArity_CarriesProvenance()
    {
        var (message, error) = FailWithParity(
            """
            M = { public Value = 42 }
            Step = state + M.Valeu
            repeat(Step(0), 1)
            """);

        var loopArity = Assert.IsType<EvalError.ArityMismatch>(Innermost(error));
        var loopTypo = Assert.Single(loopArity.InferredImplicitParameters!, note => note.Name == "Valeu");
        Assert.Equal("M.Value", loopTypo.SuggestedName);
        Assert.Contains("Did you mean 'M.Value'?", message, StringComparison.Ordinal);
    }

    // ── Multiple typos are attributed individually ─────────────────────────

    [Fact]
    public void MultipleTypos_SuggestionsAttributePerName()
    {
        var (message, _) = FailWithParity(
            """
            M = { public Value = 42 }
            M.Valeu + Math.Pie
            """);

        Assert.Contains("Did you mean 'M.Value' instead of 'Valeu'?", message, StringComparison.Ordinal);
        Assert.Contains("Did you mean 'Math.Pi' instead of 'Pie'?", message, StringComparison.Ordinal);
    }

    // ── Provenance survives transitive parameter lifting ───────────────────

    [Fact]
    public void LiftedParameter_KeepsOriginalProvenance()
    {
        // ImplicitArgumentResolver lifts Use's inferred `Valeu` through Bridge
        // and then into Helper; the eventual arity error on Helper must still
        // point at the ORIGINAL occurrence inside Use.
        var (message, error) = FailWithParity(
            """
            Lib = { public Value = 42 }
            Use = {
              open Lib
              Valeu
            }
            Bridge = Use + 1
            Helper = Bridge + 1
            Helper
            """);

        var note = SingleNote(error);
        Assert.Equal("Valeu", note.Name);
        Assert.Equal("Value", note.SuggestedName);
        Assert.NotNull(note.Span);
        Assert.Equal(4, Assert.NotNull(note.Span).Start.Line);
        Assert.Equal(3, Assert.NotNull(note.Span).Start.Column);

        Assert.Equal(
            "Property 'Helper' expects 1 parameter, but was called with 0 arguments.\n"
            + "An implicit parameter 'Valeu' was inferred at [4:3].\n"
            + "Did you mean 'Value'?",
            message);
    }

    // ── A closed list that cannot pass a formula its inputs by name ───────

    // The tutorial's shortened-name example ("Formulas That Use Formulas"). Formula lifting passes inputs by
    // binding NAME, and KineticEnergy's closed list has nothing named `distance` or `time`, so the bare
    // `Speed` stays its zero-argument demand (PAR-04, Q-15) and fails when the row reads it. The front end
    // records why on that read (ClosedListForwardingGap), and the read's own rejection explains it.
    private const string ShortenedNames =
        """
        Speed = distance / time
        KineticEnergy(m, d, t) = m * Speed ^ 2 / 2

        KineticEnergy(2, 10, 5)
        """;

    private const string ShortenedNamesMessage =
        "while evaluating call to KineticEnergy: Property 'Speed' expects 2 parameters, but was called with 0 arguments.\n"
        + "Reading 'Speed' here supplies no arguments. There are no parameters named 'distance' and 'time' in scope to pass to it. "
        + "Call 'Speed' explicitly with the values you want to pass.\n"
        + "An implicit parameter 'distance' was inferred at [1:9].\n"
        + "An implicit parameter 'time' was inferred at [1:20].";

    private static Algorithm.User BodyOf(Algorithm.User root, string name)
        => Assert.IsType<Algorithm.User>(Assert.Single(root.Properties, property => property.Name == name).Value);

    [Fact]
    public void ClosedListFormulaRead_ExplainsTheZeroArgumentsFirst_WithoutTheWeakSuggestion()
    {
        var (message, error) = FailWithParity(ShortenedNames);

        // The structured report is unchanged: the outer call's frame, the read's property frame and the
        // all-or-nothing ArityMismatch (expected 2, actual 0), positioned at the written reference `Speed`.
        Assert.Equal(new SourceSpan(2, 30, 2, 35), error.Span);
        var call = Assert.IsType<EvalError.WithContext>(error);
        Assert.Equal("KineticEnergy", Assert.IsType<CallContext>(call.ErrorContext).CalleeDescription);
        var read = Assert.IsType<EvalError.WithContext>(call.Inner);
        Assert.Equal("Speed", Assert.IsType<PropertyEvaluationContext>(read.ErrorContext).PropertyName);
        var arity = Assert.IsType<EvalError.ArityMismatch>(read.Inner);
        Assert.Equal(new EvalError.ArityMismatch(2, 0), arity with { Span = null });
        Assert.Equal(KatLangErrorCode.ArityMismatch, KatLangError.FromEvalError(error).Code);

        // The read's own note: only the names nothing in scope supplies, in Speed's declaration order.
        var gap = Assert.IsType<ClosedListForwardingGap>(arity.ForwardingGap);
        Assert.Equal("Speed", gap.ReadName);
        Assert.Equal(["distance", "time"], gap.MissingNames);

        // The explanation is the first guidance, the inference notes keep their locations, and the weak
        // `distance` -> `distinct` near-miss (two edits) is still computed but not offered beside it.
        Assert.Equal(ShortenedNamesMessage, message);
        Assert.DoesNotContain("distinct", message, StringComparison.Ordinal);
        Assert.Equal("distinct", Assert.Single(arity.InferredImplicitParameters!, static note => note.Name == "distance").SuggestedName);

        // The repair the message offers works: an explicit call with the values the programmer chooses.
        var repaired = SourceProvenance.ParseValid(
            ShortenedNames.Replace("m * Speed ^ 2", "m * Speed(d, t) ^ 2", StringComparison.Ordinal)).Evaluate();
        Assert.False(repaired.IsError);
        Assert.Equal(new Result.Atom(4), repaired.Value);
    }

    /// <summary>
    /// The note names exactly what the closed-list verdict found missing: a name the list declares, or one an
    /// enclosing parameter binding supplies (Q-04), is available. The read still receives nothing (all or
    /// nothing: the same ArityMismatch, expected 2 and actual 0). A callee whose parameters are written, so it
    /// has no inference notes, is explained all the same.
    /// </summary>
    [Theory]
    [InlineData(
        "Speed = distance / time\nKineticEnergy(m, distance, t) = m * Speed ^ 2 / 2\nKineticEnergy(2, 10, 5)",
        "time",
        "while evaluating call to KineticEnergy: Property 'Speed' expects 2 parameters, but was called with 0 arguments.\n"
        + "Reading 'Speed' here supplies no arguments. There is no parameter named 'time' in scope to pass to it. Call 'Speed' explicitly with the values you want to pass.\n"
        + "An implicit parameter 'distance' was inferred at [1:9].\n"
        + "An implicit parameter 'time' was inferred at [1:20].")]
    [InlineData(
        "Speed = distance / time\nOuter(distance) = {\n  KineticEnergy(m, t) = m * Speed ^ 2 / 2\n  KineticEnergy(2, 5)\n}\nOuter(10)",
        "time",
        "while evaluating call to Outer: while evaluating call to KineticEnergy: Property 'Speed' expects 2 parameters, but was called with 0 arguments.\n"
        + "Reading 'Speed' here supplies no arguments. There is no parameter named 'time' in scope to pass to it. Call 'Speed' explicitly with the values you want to pass.\n"
        + "An implicit parameter 'distance' was inferred at [1:9].\n"
        + "An implicit parameter 'time' was inferred at [1:20].")]
    [InlineData(
        "Speed(time, distance) = distance / time\nKineticEnergy(m, d, t) = m * Speed ^ 2 / 2\nKineticEnergy(2, 10, 5)",
        "time,distance",
        "while evaluating call to KineticEnergy: Property 'Speed' expects 2 parameters, but was called with 0 arguments.\n"
        + "Reading 'Speed' here supplies no arguments. There are no parameters named 'time' and 'distance' in scope to pass to it. Call 'Speed' explicitly with the values you want to pass.")]
    public void ClosedListFormulaRead_NamesOnlyTheUnavailableInputs(string source, string missing, string expected)
    {
        var (message, error) = FailWithParity(source);

        var arity = Assert.IsType<EvalError.ArityMismatch>(Innermost(error));
        Assert.Equal((2, 0), (arity.Expected, arity.Actual));
        Assert.Equal(missing.Split(','), Assert.IsType<ClosedListForwardingGap>(arity.ForwardingGap).MissingNames);
        Assert.Equal(expected, message);
    }

    /// <summary>
    /// Beside the explanation a near-miss is secondary guidance, kept only when strong: a bare lexical
    /// correction of a MISSING name that changes it in case alone or by one edit, and receiver-member evidence
    /// with its receiver-aware note. A one-edit correction of a name the closed list does supply would point
    /// away from the repair, so it is not offered (the message's suggestion allowance is charged as before).
    /// </summary>
    [Theory]
    [InlineData(
        "distance = 3\nSpeed = Distance / time\nK(m) = Speed + m\nK(1)",
        "while evaluating call to K: Property 'Speed' expects 2 parameters, but was called with 0 arguments.\n"
        + "Reading 'Speed' here supplies no arguments. There are no parameters named 'Distance' and 'time' in scope to pass to it. Call 'Speed' explicitly with the values you want to pass.\n"
        + "An implicit parameter 'Distance' was inferred at [2:9].\n"
        + "Did you mean 'distance'?\n"
        + "An implicit parameter 'time' was inferred at [2:20].")]
    [InlineData(
        "M = { public Value = 42 }\nUse = M.Valeu + 0\nK(q) = Use + q\nK(1)",
        "while evaluating call to K: Property 'Use' expects 1 parameter, but was called with 0 arguments.\n"
        + "Reading 'Use' here supplies no arguments. There is no parameter named 'Valeu' in scope to pass to it. Call 'Use' explicitly with the values you want to pass.\n"
        + "An implicit parameter 'Valeu' was inferred at [2:9].\n"
        + "Property 'Valeu' was not found on `M`, so the dotted call fell back to a lexical callable named 'Valeu'.\n"
        + "Did you mean 'M.Value'?")]
    [InlineData(
        "Value = 5\nSpeed = Valeu / time\nK(m, Valeu, t) = m * Speed\nK(1, 2, 3)",
        "while evaluating call to K: Property 'Speed' expects 2 parameters, but was called with 0 arguments.\n"
        + "Reading 'Speed' here supplies no arguments. There is no parameter named 'time' in scope to pass to it. Call 'Speed' explicitly with the values you want to pass.\n"
        + "An implicit parameter 'Valeu' was inferred at [2:9].\n"
        + "An implicit parameter 'time' was inferred at [2:17].")]
    public void ClosedListFormulaRead_KeepsOnlyStrongSuggestionsBesideTheExplanation(string source, string expected)
    {
        var (message, error) = FailWithParity(source);
        Assert.IsType<EvalError.ArityMismatch>(Innermost(error));
        Assert.Equal(expected, message);
    }

    /// <summary>
    /// The explanation belongs to a formula read under a closed list and to nothing else: a written call
    /// <c>Speed()</c>, a bare program-root row and a lone-reference forwarding declaration keep their own
    /// reports (the written call and the root row keep their suggestion too), and a failing read nothing
    /// demands is never evaluated.
    /// </summary>
    [Fact]
    public void OtherPathsToTheSameCallee_KeepTheirOwnReports_AndUnusedReadsStayUnevaluated()
    {
        const string speed = "Speed = distance / time\n";

        var (writtenCall, writtenError) = FailWithParity(speed + "KineticEnergy(m, d, t) = m * Speed() ^ 2 / 2\nKineticEnergy(2, 10, 5)");
        Assert.Equal(
            "while evaluating call to KineticEnergy: Callable `Speed(distance, time)` expects 2 arguments, but was called with 0 arguments.\n"
            + "An implicit parameter 'distance' was inferred at [1:9].\n"
            + "Did you mean 'distinct'?",
            writtenCall);
        Assert.Null(Assert.IsType<EvalError.ArityMismatch>(Innermost(writtenError)).ForwardingGap);

        var (rootRow, rootError) = FailWithParity(speed + "Speed");
        Assert.Equal(
            "Property 'Speed' expects 2 parameters, but was called with 0 arguments.\n"
            + "An implicit parameter 'distance' was inferred at [1:9].\n"
            + "Did you mean 'distinct'?\n"
            + "An implicit parameter 'time' was inferred at [1:20].",
            rootRow);
        Assert.Null(Assert.IsType<EvalError.ArityMismatch>(Innermost(rootError)).ForwardingGap);

        var forwarding = SourceProvenance.ExpectFrontEndError(speed + "KineticEnergy(m, d, t) = Speed\nKineticEnergy(2, 10, 5)")
            .Where(static diagnostic => diagnostic.Severity == DiagnosticSeverity.Error)
            .ToArray();
        Assert.Equal([DiagnosticCode.UnforwardableParameter, DiagnosticCode.UnforwardableParameter], forwarding.Select(static d => d.Code));
        Assert.All(forwarding, static d => Assert.DoesNotContain("supplies no arguments", d.Message, StringComparison.Ordinal));

        // Lazy demand: a definition never called, and a read in a branch the run never selects, are never evaluated.
        Assert.Equal(new Result.Atom(7), SourceProvenance.ParseValid(speed + "KineticEnergy(m, d, t) = m * Speed ^ 2 / 2\n7").Evaluate().Value);
        Assert.Equal(new Result.Atom(2), SourceProvenance.ParseValid(speed + "KineticEnergy(m, d, t) = if(true, m, Speed)\nKineticEnergy(2, 10, 5)").Evaluate().Value);
    }

    /// <summary>
    /// The one public error of a failing run: the plain and counted evaluators, both engine entries and the
    /// asynchronous twin (forced through its own cache seam) agree on its message, and both engine entries on its
    /// code and span. Returns the synchronous engine's error and the plain evaluator's structured one.
    /// </summary>
    private static async Task<(KatLangError Public, EvalError Plain)> PublicFailure(string source)
    {
        var (message, plain) = FailWithParity(source);
        var synchronous = Assert.Single(Assert.IsType<RunResult.EvalFailure>(KatLangEngine.Run(source)).Errors);
        var asynchronous = Assert.Single(Assert.IsType<RunResult.EvalFailure>(await KatLangEngine.RunAsync(source)).Errors);
        var twin = await KatLang.Tests.AsyncEvaluation.AsyncEvaluationHarness.Complete(
            Evaluator.RunCountedAsync(Program(source), new KatLang.Tests.AsyncEvaluation.PassThroughAsyncZeroArgPropertyResultCache()));
        Assert.True(twin.IsError);
        Assert.Equal(message, synchronous.Message);
        Assert.Equal(message, asynchronous.Message);
        Assert.Equal(message, KatLangError.FromEvalError(twin.Error).Message);
        Assert.Equal((synchronous.Code, synchronous.Span), (asynchronous.Code, asynchronous.Span));
        return (synchronous, plain);
    }

    private static Result ValueOf(string source)
    {
        var result = SourceProvenance.ParseValid(source).Evaluate();
        Assert.False(result.IsError, $"expected a value for: {source}");
        return result.Value;
    }

    /// <summary>
    /// A DOTTED structural member read under a closed list keeps its own report, without the explanation (the current
    /// policy). The same closed-list gate blocks it as it blocks a bare name: a list that binds <c>x</c>, an inferring
    /// definition and an enclosing <c>x</c> lift it, and the explicit call <c>Lib.F(z)</c> runs. But the verdict is not
    /// recorded on the dot path, and its rejection is the member's receiver-aware ArityMismatch over the whole written
    /// path. Any advice to call it would have to name that path: a bare <c>F(z)</c> in K is an undeclared name.
    /// </summary>
    [Fact]
    public async Task ClosedListDottedMemberRead_KeepsItsOwnArityReport()
    {
        const string library = "Lib = {\n  public F(x) = x * 2\n}\n";
        const string source = library + "K(z) = Lib.F + 1\nK(5)";

        var (error, plain) = await PublicFailure(source);
        Assert.Equal(KatLangErrorCode.ArityMismatch, error.Code);
        Assert.Equal("while evaluating call to K: Property 'F' on `Lib` expects 1 parameter, but was called with 0 arguments.", error.Message);
        Assert.Equal(new SourceSpan(4, 8, 4, 13), error.Span);
        Assert.Equal("[4:8] " + error.Message, error.ToTerminalSafeString());
        var arity = Assert.IsType<EvalError.ArityMismatch>(Innermost(plain));
        Assert.Equal((1, 0), (arity.Expected, arity.Actual));
        Assert.Null(arity.ForwardingGap);

        // The read stays the argumentless dot path `Lib.F`.
        var read = Assert.IsType<Expr.DotCall>(Assert.IsType<Expr.Binary>(Assert.Single(BodyOf(SourceProvenance.ParseValid(source).Root, "K").Output)).Left);
        Assert.Null(read.Args);

        Assert.Equal(new Result.Atom(11), ValueOf(library + "K(x) = Lib.F + 1\nK(5)"));
        Assert.Equal(new Result.Atom(11), ValueOf(library + "K = Lib.F + 1\nK(5)"));
        Assert.Equal(new Result.Atom(7), ValueOf(library + "Outer(x) = {\n  K(z) = Lib.F + 1\n  K(5)\n}\nOuter(3)"));
        Assert.Equal(new Result.Atom(11), ValueOf(library + "K(z) = Lib.F(z) + 1\nK(5)"));
        Assert.Equal(DiagnosticCode.UndeclaredIdentifier, Assert.Single(SourceProvenance.ExpectFrontEndError(library + "K(z) = F(z) + 1\nK(5)")).Code);
    }

    /// <summary>
    /// A CLAUSE-FAMILY read under a closed list keeps its own report, without the explanation (the current policy). The
    /// gate blocks it like a bare name, and the resolver records the read's missing name, but the rejection is the
    /// family's own zero-argument contract: <see cref="EvalError.NoMatchingBranch"/> at the written name, which never
    /// carries the note. The family still lifts where the name is available, and the explicit call runs. A family whose
    /// clauses name no input has no lifting signature, so its read records nothing.
    /// </summary>
    [Fact]
    public async Task ClosedListClauseFamilyRead_KeepsItsOwnBranchReport()
    {
        const string family = "F(0) = 0\nF(x) = x * 2\n";
        const string source = family + "K(z) = F + 1\nK(5)";

        var (error, plain) = await PublicFailure(source);
        Assert.Equal(KatLangErrorCode.NoMatchingBranch, error.Code);
        Assert.Equal("while evaluating call to K: No matching branch for 'F'", error.Message);
        Assert.Equal(new SourceSpan(3, 8, 3, 9), error.Span);
        Assert.Equal("[3:8] " + error.Message, error.ToTerminalSafeString());
        Assert.IsType<EvalError.NoMatchingBranch>(Innermost(plain));

        Expr.Resolve ReadIn(string program)
            => Assert.IsType<Expr.Resolve>(Assert.IsType<Expr.Binary>(Assert.Single(BodyOf(SourceProvenance.ParseValid(program).Root, "K").Output)).Left);
        Assert.Equal(["x"], Assert.IsType<ClosedListForwardingGap>(ReadIn(source).ForwardingGap).MissingNames);

        Assert.Equal(new Result.Atom(11), ValueOf(family + "K(x) = F + 1\nK(5)"));
        Assert.Equal(new Result.Atom(11), ValueOf(family + "K = F + 1\nK(5)"));
        Assert.Equal(new Result.Atom(7), ValueOf(family + "Outer(x) = {\n  K(z) = F + 1\n  K(5)\n}\nOuter(3)"));
        Assert.Equal(new Result.Atom(11), ValueOf(family + "K(z) = F(z) + 1\nK(5)"));

        const string unnameable = "S(1) = 1\nS(-1) = -1\nK(z) = S + 0\nK(5)";
        var (unnameableError, _) = await PublicFailure(unnameable);
        Assert.Equal(KatLangErrorCode.NoMatchingBranch, unnameableError.Code);
        Assert.Equal("while evaluating call to K: No matching branch for 'S'", unnameableError.Message);
        Assert.Null(ReadIn(unnameable).ForwardingGap);
    }

    /// <summary>
    /// One message on every public route: the asynchronous twin (forced through its own cache seam), both
    /// engine entries, and the terminal-safe rendering the CLI writes.
    /// </summary>
    [Fact]
    public async Task ClosedListFormulaRead_MessageAgreesOnTheTwinTheEngineAndTerminalRendering()
    {
        var (error, _) = await PublicFailure(ShortenedNames);
        Assert.Equal(ShortenedNamesMessage, error.Message);
        Assert.Equal(KatLangErrorCode.ArityMismatch, error.Code);
        Assert.Equal(new SourceSpan(2, 30, 2, 35), error.Span);
        Assert.Equal("[2:30] " + ShortenedNamesMessage, error.ToTerminalSafeString());
    }

    /// <summary>
    /// The note is diagnostic-only and belongs to the reading OCCURRENCE, never to the callee: one callee read
    /// under two closed lists carries a different note at each read (each names only what its own scope
    /// lacks), a read the closed list fully supplies is lifted and carries none, and the note is invisible to
    /// record equality and to the public surface.
    /// </summary>
    [Fact]
    public void ForwardingGap_IsDiagnosticOnly_AndOwnedByTheReadingOccurrence()
    {
        const string definitions =
            """
            Speed = distance / time
            Partial(m, distance) = Speed + m
            Bare(m) = Speed + m
            Full(distance, time) = Speed + 0

            """;
        var root = SourceProvenance.ParseValid(definitions + "1").Root;
        Expr ReadIn(string owner) => Assert.IsType<Expr.Binary>(Assert.Single(BodyOf(root, owner).Output)).Left;

        Assert.Equal(["time"], Assert.IsType<ClosedListForwardingGap>(Assert.IsType<Expr.Resolve>(ReadIn("Partial")).ForwardingGap).MissingNames);
        var bare = Assert.IsType<Expr.Resolve>(ReadIn("Bare"));
        Assert.Equal(["distance", "time"], Assert.IsType<ClosedListForwardingGap>(bare.ForwardingGap).MissingNames);
        // Full's list supplies both names: the read is lifted to Speed(distance, time), and nothing is recorded.
        Assert.Null(Assert.IsType<Expr.Resolve>(Assert.IsType<Expr.Call>(ReadIn("Full")).Function).ForwardingGap);

        // Each evaluated read explains only its own scope's gap.
        Assert.Contains(
            "There is no parameter named 'time' in scope to pass to it.",
            FailWithParity(definitions + "Partial(1, 10)").Message,
            StringComparison.Ordinal);
        Assert.Contains(
            "There are no parameters named 'distance' and 'time' in scope to pass to it.",
            FailWithParity(definitions + "Bare(1)").Message,
            StringComparison.Ordinal);

        // Equality-transparent, kept by `with` copies, and internal.
        Assert.Equal(new Expr.Resolve("Speed") { Span = bare.Span }, bare);
        Assert.Same(bare.ForwardingGap, (bare with { }).ForwardingGap);
        Assert.Null((bare with { Name = "AnotherFormula" }).ForwardingGap);
        Assert.False(typeof(ClosedListForwardingGap).IsPublic);
        Assert.DoesNotContain(
            typeof(Expr.Resolve).GetProperties(System.Reflection.BindingFlags.Instance | System.Reflection.BindingFlags.Public),
            static property => property.Name == "ForwardingGap");
        Assert.DoesNotContain(
            typeof(EvalError.ArityMismatch).GetProperties(System.Reflection.BindingFlags.Instance | System.Reflection.BindingFlags.Public),
            static property => property.Name == "ForwardingGap");
    }

    /// <summary>
    /// The policy reads the winning distance the selection already computed — no second spelling search:
    /// a case-only respelling is 0 and an adjacent transposition 1, both one-edit lexical corrections, while
    /// <c>distance</c> → <c>distinct</c> is two edits and a receiver member is never a lexical correction.
    /// </summary>
    [Theory]
    [InlineData("Valeu", "Value", 1, true)]
    [InlineData("Distance", "distance", 0, true)]
    [InlineData("distance", "distinct", 2, false)]
    public void LexicalSelection_RecordsItsWinningDistance(string written, string candidate, int distance, bool oneEdit)
    {
        var lexical = Assert.IsType<NameSuggestion>(NameSuggestions.SelectLexicalName(written, [candidate], observations: null));
        Assert.Equal(candidate, lexical.EligibleName);
        Assert.Equal(distance, lexical.Distance);
        Assert.Equal(oneEdit, lexical.IsOneEditLexicalCorrection);

        var member = Assert.IsType<NameSuggestion>(NameSuggestions.SelectReceiverMember(written, [candidate], "M", observations: null));
        Assert.Equal($"M.{candidate}", member.EligibleName);
        Assert.True(member.IsReceiverMember);
        Assert.False(member.IsOneEditLexicalCorrection);
    }

    // ── Suggestion distance basics (internal engine sanity) ────────────────

    [Theory]
    [InlineData("Valeu", "Value", 1)] // adjacent transposition
    [InlineData("Pie", "Pi", 1)]      // deletion
    [InlineData("fitler", "filter", 1)]
    [InlineData("Count", "count", 1)] // case substitution (case-insensitive rule short-circuits before this)
    [InlineData("alfa", "alpha", 2)]
    public void OptimalStringAlignmentDistance_MatchesExpected(string a, string b, int expected)
        => Assert.Equal(expected, NameSuggestions.OptimalStringAlignmentDistance(a, b));
// Pins first-occurrence provenance when ONE inferred name occurs TWICE inside a single
// node -- a shape no pre-campaign test had. NOTE: the span these assert comes from the
// detector's RecordFirstOccurrence recorder, NOT from the undeclared-name diagnostic span
// search (ParameterDetector.FindFirstResolveSpans, which replaced the per-name search whose
// `??` chains mutants 1117/1127 targeted); that search is pinned by
// FrontEndDagComplexityTests.Detector_UndeclaredNameSpans_AreFoundInOneWalk.

    [Fact]
    public void ImplicitParameterProvenance_TakesFirstOccurrenceAcrossBinaryOperands()
    {
        // `xx` occurs on BOTH operands; provenance must point at the FIRST.
        var (_, error) = FailWithParity("K = xx + xx\nK");

        var note = SingleNote(error);
        Assert.Equal("xx", note.Name);
        Assert.NotNull(note.Span);
        Assert.Equal(1, Assert.NotNull(note.Span).Start.Line);
        Assert.Equal(5, Assert.NotNull(note.Span).Start.Column);
    }

    [Fact]
    public void ImplicitParameterProvenance_TakesCalleeOccurrenceBeforeArgument()
    {
        // `xx` is both the callee and its own argument; the callee occurrence is first.
        var (_, error) = FailWithParity("K = xx(xx)\nK");

        var note = SingleNote(error);
        Assert.Equal("xx", note.Name);
        Assert.NotNull(note.Span);
        Assert.Equal(5, Assert.NotNull(note.Span).Start.Column);
    }
}
