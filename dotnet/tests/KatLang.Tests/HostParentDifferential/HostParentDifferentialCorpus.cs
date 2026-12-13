using System.Collections.ObjectModel;
using System.Runtime.CompilerServices;

namespace KatLang.Tests;

/// <summary>
/// One host-built AST differential case (HOST-DIFF-1). The program is CONSTRUCTED directly as a C#
/// AST, typically carrying PRE-WIRED <see cref="ScopeCtx"/> parent chains (a shape no source
/// program produces). The SAME object graph is evaluated by the C# evaluator
/// (<see cref="HostParentDifferentialHarness"/>) and encoded for Lean by <see cref="LeanAstEncoder"/>;
/// the generated <c>lean/CoreTests/HostParentDifferential.lean</c> then guards Lean's observation of
/// that encoding against the recorded C# one.
/// </summary>
/// <param name="Id">Stable case id (<c>HP-NNx</c>); the generated Lean name is derived from it.</param>
/// <param name="Description">What the case pins.</param>
/// <param name="Program">The ONE immutable program graph both sides consume.</param>
/// <param name="WatchedProperties">Property names whose published zero-argument cache entries are
/// compared (C# published entries per binding name vs Lean <c>zeroArgPropertyCache</c> entries), on
/// success and failure alike (KL-06).</param>
/// <param name="Divergence">Non-null exactly for a reviewed Lean/C# model divergence:
/// the case is excluded from the comparable partition, and both sides' differing observations are
/// pinned instead (C# by <c>HostParentDifferentialTests</c>, Lean by a generated guard).</param>
public sealed record HostParentCase(
    string Id,
    string Description,
    Expr Program,
    IReadOnlyList<string> WatchedProperties,
    HostParentDivergence? Divergence = null)
{
    /// <summary>The Lean definition name of the case (<c>HP-01a</c> → <c>hp_01a</c>).</summary>
    public string LeanName => Id.Replace("-", "_", StringComparison.Ordinal).ToLowerInvariant();

    /// <summary>
    /// The reviewed number of executed ticks. The generator requires it of C#'s generic, optimized and suspending async
    /// routes before it guards the final <c>tickCounter</c> of Lean's counted run at it
    /// (<c>HostParentDifferentialTests.RequireReviewedTicks</c>). A case that names a tick builtin or executes
    /// <c>tick()</c> on any route must have one, and <c>0</c> is a valid count: the generator refuses such a case
    /// without one and names it (<c>HostParentDifferentialTests.ReviewedTicks</c>).
    /// </summary>
    public int? ExpectedTickCount { get; init; }

    /// <summary>
    /// Opts a source witness into the Q-59 <c>exposureAgrees</c> guard. The witness must carry its original
    /// front-end classification and have no host-wired parent: exactly the programs with a recorded classification
    /// source (<see cref="HostParentDifferentialCorpus.ClassifiedSourceOf"/>) claim it. The corpus-wide
    /// <c>ExposureJudgmentCorpus</c> skips the host-parent corpus.
    /// </summary>
    public bool JudgesExposure { get; init; }
}

/// <summary>
/// A reviewed, machine-checked model divergence: the exact C# neutral observation, the exact Lean
/// neutral observation of the encoded program, and the named reason (an owner-level decision, not
/// an encoder gap). Both observations are hand-reviewed constants, never regenerated from a run.
/// None is pinned today: the R-1 head-repeat witnesses HP-25a…h were divergent from December 2026 until
/// the owner decision of 2026-12-05, which made both engines select a held member again at every execution.
/// </summary>
public sealed record HostParentDivergence(string Reason, string CSharpNeutral, string LeanNeutral);

/// <summary>
/// The host-parent differential corpus: the HP-01..HP-14 matrix of HOST-DIFF-1 (and DECON-CACHE-2's HP-15,
/// KL-06's failed-run publications HP-16, KL-07's neutral-text collision HP-17, EXPORTED-DETACHED's mis-exposed trees HP-18
/// and R-1's retained runtime-alias cells HP-19 (both rules replaced by owner decision 2026-12-12, option B, under which
/// most of their witnesses give values), with their open route HP-20 and the open-target rule's
/// witnesses HP-22, whose HP-22t…z carry several admissions in a fixed order for the admission-evidence comparison,
/// and the same evidence at a supplied link receiver's callee, a planned `.Algorithm` invocation's receiver and a supplied
/// link's dotted receiver's head, HP-24; the early-route witnesses of the held member call, HP-25, whose HP-25a…h were
/// the corpus's reviewed divergences until the owner decision of 2026-12-05; the further receiver shapes, HP-26; the source witnesses of three
/// alias studies, HP-29 to HP-31, and of the `.Algorithm` route classification, HP-32, whose trees are the front end's
/// own classification (except HP-29c, the host-built collision control of the unnamed alias's reuse reason), the duplicate name rule over the structural parent search's programs, HP-33, the alias declaration rule's
/// SYN witnesses and controls, HP-34, and the host-built runtime-row aliases whose `.Algorithm` route selects a declared
/// member, HP-35, with three ordinary-source controls, the alias declaration rule's written-target comparison
/// constructor by constructor, HP-36, its kind, opens and own declarations, HP-37, copies of one declaration under the
/// open walk, HP-38, Option K's worksheet with its two successful controls, HP-39,
/// the duplicate name rule over the direct member selection's programs, HP-40, a duplicate name before a missing output,
/// HP-41, the one declaration rule over standalone algorithms, HP-42, and the duplicate name rule over the `open` target's programs, HP-43)
/// plus the discovered shapes (record-equal / shared / reused host objects,
/// parent-replacing wiring routes, alias and family variants). Every program of HP-19 to HP-32, HP-35 and HP-39 that is the front end's
/// own classification of ordinary source is also judged by Lean's exposure judgment
/// (<see cref="HostParentCase.JudgesExposure"/>). Pure, Lean-representable ASTs only: no host
/// operations, integer numbers.
/// A raw host chain has no implicit prelude level; the module controls pin this boundary too.
/// </summary>
public static class HostParentDifferentialCorpus
{
    /// <summary>
    /// HP-29's source (the propertyless-alias refusal's witness S6, December 2026): <c>Wrap</c> returns a call reference
    /// whose callee is the inline block <c>{ y.M }</c>, an alias with no property of its own, and <c>X.Algorithm</c>
    /// projects it. Until the owner decision of 2026-12-12 (option B) <c>RetainedCellReuseMessageTests</c> pinned the
    /// refusal's diagnostic text from this same source; the program now returns a value.
    /// </summary>
    internal const string UnnamedAliasReuse = """
        Cap(meta r) = r
        Wrap(g) = Cap(g(0))
        F(y) = {
          P = X.Algorithm(5)
          Sel(k) = if(k == 0, Wrap({ y.M }), if(k == 1, P, 7))
          Cap(Sel(0))
        }
        B = F({ M(k) = k + 1 }).Algorithm
        X = B(0)
        B(7), X.Algorithm(0), B(1)
        """;

    /// <summary>
    /// HP-25o's source: the held member call's witness W, verbatim the tracked
    /// <c>docs/design/experiments/receiver-head/witness.kat</c> (<c>HostParentDifferentialTests</c> pins the two equal).
    /// <c>Hold(v)</c> holds the dotted call <c>Box.Mk(5)</c> supplied in the root alias <c>A</c>'s computation; <c>A(1)</c>
    /// inspects its argument count while <c>F(1)</c> is attached, and <c>B(2)</c>'s exported <c>Q</c> executes it. Every
    /// execution of a held member call selects its member again (owner decision 2026-12-05), and since owner decision
    /// 2026-12-12 (option B: an exported calculation inherits nothing from its reader) that execution reads inside
    /// <c>F(1)</c> and is admitted; until then <c>Q</c> served the detached <c>F(1)</c> and the execution was refused at <c>Mk</c>.
    /// </summary>
    internal const string HeldMemberCallWitness = """
        Cap(meta r) = r
        Hold(v) = {
          G(x) = if(x == 0, [v], Cap(v).Arguments.count)
          Cap(G(0))
        }
        F(y) = {
          Box = { public Mk(k) = if(true, k + 1, y + 0) }
          P = A(0)
          Q = P[0]
          Sel(k) = if(k == 0, Hold(Box.Mk(5)), if(k == 1, P, if(k == 2, Q, 7)))
          Cap(Sel(0))
        }
        B = F(1).Algorithm
        A = B(0).Algorithm
        B(7), A(0), B(1), A(1), B(2)

        """;

    /// <summary>
    /// HP-25v's source (December 2026): TWO HELD PLANS OF IDENTICAL TEXT IN ONE CONTEXT. W with <c>Hold(v, w)</c> holding two
    /// written <c>Box.Mk(5)</c> calls: two plan cells supplied in the same <c>Sel(0)</c> activation, with the same receiver path,
    /// member and arguments, so a plan's context and path text cannot tell them apart. <c>A(1)</c> classifies the first's
    /// route while <c>F(1)</c> is attached, the extra row <c>B(1)[1]</c> classifies and executes the second attached, and
    /// <c>B(2)</c>'s exported <c>Q</c> executes the first, admitted (refused at <c>Mk</c> while <c>Q</c> served the detached
    /// <c>F(1)</c>, until owner decision 2026-12-12, option B). The held plan events attribute each decision to its own cell
    /// (<c>HeldPlanEventTrace</c>).
    /// </summary>
    internal const string TwoHeldPlansWitness = """
        Cap(meta r) = r
        Hold(v, w) = {
          G(x) = if(x == 0, [v, w], Cap(v).Arguments.count)
          Cap(G(0))
        }
        F(y) = {
          Box = { public Mk(k) = if(true, k + 1, y + 0) }
          P = A(0)
          Q = P[0]
          Sel(k) = if(k == 0, Hold(Box.Mk(5), Box.Mk(5)), if(k == 1, P, if(k == 2, Q, 7)))
          Cap(Sel(0))
        }
        B = F(1).Algorithm
        A = B(0).Algorithm
        B(7), A(0), B(1), A(1), B(1)[1], B(2)

        """;

    /// <summary>
    /// HP-25x's source (2026-12-09): THE WINDOWS OF THE HELD PLAN EVIDENCE JOIN. W whose held plan <c>Box.Mk(5)</c> reads
    /// <c>Box</c> as <c>F</c>'s own member, with HP-25c's early <c>.Algorithm</c> (the route's classification, then the
    /// callee cell's projection), and an ordinary read of ANOTHER <c>Box</c>, provided by <c>open Lib.Sub</c> in the root
    /// function <c>Z</c>, in <c>Sel</c>'s test inside <c>A</c>'s computation. That read is the run's one consumption, at
    /// another site: the last consumption before the route's classification, in the route's own window, and the last
    /// before the callee cell's projection, one window earlier. <c>HeldPlanEventTrace</c> joins an event only to the last
    /// consumption of its own window at its own site, so no event owns it, as Lean's state-free recomputation finds.
    /// </summary>
    internal const string HeldPlanWindowWitness = """
        Cap(meta r) = r
        Z(t) = {
          open Lib.Sub
          Lib = {
            public Sub = {
              public Box = { public Mk(k) = k + 1 }
              0
            }
            0
          }
          Box.Mk(t) - t - 1
        }
        Hold(v) = {
          G(x) = if(x == 0, [v], Cap(v).Algorithm(5))
          Cap(G(0))
        }
        F(y) = {
          Box = { public Mk(k) = if(true, k + 1, y + 0) }
          P = A(0)
          Q = P[0]
          Sel(k) = if(k == Z(0), Hold(Box.Mk(5)), if(k == 1, P, if(k == 2, Q, 7)))
          Cap(Sel(0))
        }
        B = F(1).Algorithm
        A = B(0).Algorithm
        B(7), A(0), B(1), A(1), B(2)

        """;

    /// <summary>The member line of <see cref="HeldMemberCallWitness"/> and <see cref="TwoHeldPlansWitness"/>.</summary>
    internal const string HeldMemberLine = "  Box = { public Mk(k) = if(true, k + 1, y + 0) }\n";

    /// <summary>
    /// What replaces <see cref="HeldMemberLine"/> when the held call reaches <c>Box</c> through <c>open Lib.Sub</c>, whose
    /// target step <c>Sub</c> reads <c>F</c>'s <c>y</c> (HP-25t, HP-25w).
    /// </summary>
    internal const string HeldOpenLines = "  open Lib.Sub\n  Lib = {\n    public Sub = {\n      public Box = { public Mk(k) = k + 1 }\n      y\n    }\n    0\n  }\n";

    internal static string UnnamedAliasReaderFirst => UnnamedAliasReuse.Replace(
        "B(7), X.Algorithm(0), B(1)", "B(7), B(1), X.Algorithm(0)", StringComparison.Ordinal);

    /// <summary>
    /// HP-29c's host-built tree, the S6 refusal's collision control: a conditional family named <c>an enclosing call</c>
    /// whose one branch declares <c>alias</c>, read as <c>an enclosing call.alias</c>. Reading a member declared only in
    /// branches is refused with the description, name and conditional exposure that HP-29a's placeholders had, and
    /// with no required names; only the reason differed (<see cref="LocalOnlyPropertyReason.Exposure"/> here,
    /// <see cref="LocalOnlyPropertyReason.UnnamedAliasReuse"/> there; owner decision of 2026-12-04) until the owner
    /// decision of 2026-12-12 (option B), since which HP-29a returns a value. <c>RetainedCellReuseMessageTests</c> pins
    /// its message and payload from this same tree.
    /// </summary>
    internal static Expr ConditionalMemberWithTheUnnamedAliasFields()
        => Program([],
            [Prop("an enclosing call", new Algorithm.Conditional(null, L<Expr>(),
                L(new CondBranch(new Pattern.Bind("x"), BodyWith([Prop("alias", Body(N(1)))], N(0))))))],
            Dot(R("an enclosing call"), "alias"));

    /// <summary>
    /// HP-32's source, the `.Algorithm` route classification witness AR-R1 (owner decision 2026-12-04;
    /// <c>docs/design/experiments/algorithm-route-admission.md</c>): <c>Hold(v)</c> keeps the captured CALL FORM
    /// <c>(Box.Algorithm)(5)</c>, whose receiver declares the local-only member <c>Algorithm</c> (it reads <c>F</c>'s
    /// <c>y</c>), inside the retained cell of the exported root alias <c>A</c>. The row <c>A(1)</c> asks
    /// <c>Cap(v).Arguments.count</c>, which only CLASSIFIES the plan's route — the member, not the intrinsic — without
    /// consuming the member; the exported reader <c>P = A(0)</c> under <c>B(1)</c> then reads <c>A</c>'s cell inside
    /// <c>F(1)</c> (until owner decision 2026-12-12, option B, it detached <c>F(1)</c>'s activation and its reuse was judged).
    /// <c>ARGS</c> is the route-dependent operation, <c>CALLEE</c> the held
    /// invocation and <c>ROWS</c> the root rows.
    /// </summary>
    internal const string AlgorithmRouteClassification = """
        Cap(meta r) = r
        Hold(v) = {
          G(x) = if(x == 0, [v], ARGS)
          Cap(G(0))
        }
        F(y) = {
          Box = { public Algorithm(k) = if(true, k + 1, y + 0) }
          P = A(0)
          Q = P[0]
          Sel(k) = if(k == 0, Hold(CALLEE), if(k == 1, P, if(k == 2, Q, 7)))
          Cap(Sel(0))
        }
        B = F(1).Algorithm
        A = B(0).Algorithm
        ROWS
        """;

    /// <summary>
    /// HP-39's common prefix, Option K's worksheet (owner decision recorded 2026-12-06, replaced by owner decision 2026-12-12,
    /// option B; the portable case <c>exported-property-reads-through-callable-of-its-own-call</c>): <c>P</c> statically selects only the root alias
    /// <c>B</c>, so it is exported, and <c>B = F(1).Algorithm</c> is the callable <c>G</c> inside <c>F(1)</c>. Every HP-39
    /// program is this text, through <c>B = F(1).Algorithm</c> and its line break, followed by its own rows
    /// (<see cref="OptionKWorksheet"/>), exactly as the portable case and its two probes write it.
    /// </summary>
    internal const string OptionKWorksheetPrefix = """
        Cap(meta r) = r

        F(y) = {
          G(k) = if(k == 0, y, P)
          P = B(0) + 0
          Cap(G(0))
        }

        B = F(1).Algorithm

        """;

    /// <summary>Option K's worksheet with <paramref name="rows"/> after its common prefix (<see cref="OptionKWorksheetPrefix"/>).</summary>
    internal static string OptionKWorksheet(string rows) => OptionKWorksheetPrefix + rows;

    /// <summary>The AR-R1 witness itself: <see cref="AlgorithmRouteClassification"/> with the argument count, the call form and rows <c>B(7), A(0), A(1), B(1)</c>.</summary>
    internal static string AlgorithmRouteWitness(
        string args = "Cap(v).Arguments.count", string callee = "(Box.Algorithm)(5)", string rows = "B(7), A(0), A(1), B(1)")
        => AlgorithmRouteClassification.Replace("ARGS", args, StringComparison.Ordinal)
            .Replace("CALLEE", callee, StringComparison.Ordinal).Replace("ROWS", rows, StringComparison.Ordinal);

    /// <summary>
    /// HP-32's control with no retained cell (the owner brief's <c>Example(y)</c>): the captured call form
    /// <c>(Box.Algorithm)(5)</c> over a local-only member that divides by <c>y</c>. Its argument count is 1 and its
    /// invocation is the division by zero, whatever the route classification records.
    /// </summary>
    internal const string AlgorithmRouteExample = """
        Cap(meta r) = r
        Example(y) = {
          Box = { public Algorithm(k) = k / y }
          Held = Cap((Box.Algorithm)(5))
          ROWS
        }
        Example(0)
        """;

    internal const string EscapedAliasCall = """
        Cap(meta r) = r
        Inc(x) = x + 1
        Dbl(x) = x * 2
        Sel(k) = if(k + tick() == 2, Cap(Inc(0)), Cap(Dbl(0)))
        F(y) = {
          A = Sel(y).Algorithm
          P = [A(5)]
          P[0]
        }
        F(1)
        """;

    // ── AST vocabulary ───────────────────────────────────────────────────────────────────────

    private static ReadOnlyCollection<T> L<T>(params T[] items) => Array.AsReadOnly(items);
    private static Expr R(string name) => new Expr.Resolve(name);
    private static Expr X(string name) => new Expr.Param(name);
    private static Expr N(int value) => new Expr.Num(value);
    /// <summary>A HOST-BUILT string literal: unlike a source literal, it may hold the quote character.</summary>
    private static Expr Str(string value) => new Expr.StringLiteral(value);
    private static Expr ListOf(params Expr[] items) => new Expr.ListLiteral(new OutputBundle(items));
    private static Expr Add(Expr a, Expr b) => new Expr.Binary(BinaryOp.Add, a, b);
    private static Expr Sub(Expr a, Expr b) => new Expr.Binary(BinaryOp.Sub, a, b);
    private static Expr Mul(Expr a, Expr b) => new Expr.Binary(BinaryOp.Mul, a, b);
    private static Expr Div(Expr a, Expr b) => new Expr.Binary(BinaryOp.Div, a, b);
    private static Expr Call(string name, params Expr[] args) => new Expr.Call(R(name), new OutputBundle(args));
    private static Expr Call(Expr callee, params Expr[] args) => new Expr.Call(callee, new OutputBundle(args));
    private static Expr Dot(Expr target, string name) => new Expr.DotCall(target, name, null);
    private static Expr Block(Algorithm algorithm) => new Expr.AlgorithmExpr(algorithm);

    private static Algorithm.User Body(params Expr[] rows) => new(null, L<ParameterPattern>(), L<Expr>(), L<Property>(), new OutputBundle(rows));
    private static Algorithm.User BodyWith(Property[] properties, params Expr[] rows)
        => new(null, L<ParameterPattern>(), L<Expr>(), L(properties), new OutputBundle(rows));
    private static Algorithm.User Fn(string[] parameters, params Expr[] rows)
        => new(null, L(parameters.Select(p => (ParameterPattern)new CaptureParameterPattern(p)).ToArray()), L<Expr>(), L<Property>(), new OutputBundle(rows));
    private static Algorithm.User FnWith(string[] parameters, Property[] properties, params Expr[] rows)
        => new(null, L(parameters.Select(p => (ParameterPattern)new CaptureParameterPattern(p)).ToArray()), L<Expr>(), L(properties), new OutputBundle(rows));
    private static Algorithm.User Namespace(params Property[] members)
        => new(null, L<ParameterPattern>(), L<Expr>(), L(members), OutputBundle.Empty);

    private static Property Prop(string name, Algorithm value, bool isPublic = false) => new(name, value, isPublic);
    private static Property Public(string name, Algorithm value) => new(name, value, IsPublic: true);
    private static Property Local(string name, Algorithm value, params string[] required)
        => new(name, value, IsPublic: false, PropertyExposure.LocalOnlyCapturedAncestorParameters) { RequiredAncestorParameters = L(required) };

    private static ScopeCtx Scope(ScopeCtx? parent, params Property[] properties)
        => new(parent, L<Expr>(), L(properties));
    private static ScopeCtx ScopeOpening(ScopeCtx? parent, Expr[] opens, params Property[] properties)
        => new(parent, L(opens), L(properties));

    /// <summary>An opened inline block whose PRE-WIRED parent is <paramref name="parent"/> (the route that keeps it).</summary>
    private static Expr OpenBlock(ScopeCtx parent, Expr[] opens, params Property[] members)
        => Block(new Algorithm.User(parent, L<ParameterPattern>(), L(opens), L(members), OutputBundle.Empty));

    /// <summary>The root program: <c>open</c> the targets, declare <paramref name="properties"/>, emit <paramref name="rows"/>.</summary>
    private static Expr Program(Expr[] opens, Property[] properties, params Expr[] rows)
        => Block(new Algorithm.User(null, L<ParameterPattern>(), L(opens), L(properties), new OutputBundle(rows)));

    /// <summary>The established host pattern: <c>open { public Run = rows; members }</c> whose parent is <paramref name="scope"/>; output <c>Run</c>.</summary>
    private static Expr OpenedThrough(ScopeCtx scope, Expr[] rows, params Property[] members)
        => Program([OpenBlock(scope, [], [Public("Run", Body(rows)), .. members])], [], R("Run"));

    /// <summary>Two opened blocks: <c>RunA = rowA</c> under <paramref name="a"/>, <c>RunB = rowB</c> under <paramref name="b"/>, each with its own <c>G(x) = P</c>; output <c>RunA, RunB</c>.</summary>
    private static Expr OpenedTwo(ScopeCtx a, Expr rowA, ScopeCtx b, Expr rowB, Func<Property[]>? members = null)
        => Program(
            [OpenBlock(a, [], [Public("RunA", Body(rowA)), .. members?.Invoke() ?? [GReader()]]),
             OpenBlock(b, [], [Public("RunB", Body(rowB)), .. members?.Invoke() ?? [GReader()]])],
            [], R("RunA"), R("RunB"));

    /// <summary>
    /// <c>tick()</c>, called as the builtin itself: a raw host chain has no prelude level, so no name
    /// reaches it. The one inline builtin <see cref="LeanAstEncoder"/> encodes.
    /// </summary>
    private static Expr Tick() => Call(Block(new Algorithm.Builtin(BuiltinId.tick)));

    /// <summary>
    /// <c>P = tick()</c>: THE EVALUATION WITNESS. Each evaluation of <c>P</c> returns the run's next
    /// tick, so a cache hit returns the first evaluation's <c>1</c> and a second owner returns
    /// <c>2</c>: the values say how many owners a run has. <c>P</c> is self-contained, as an exported
    /// property must be. (Until EXPORTED-DETACHED, November 2026, the witness was <c>P = x</c>, read
    /// dynamically from whichever caller came first; an exported calculation now inherits nothing from its
    /// reader, so that read is refused — HP-18a. The readers' arguments 1 and 2 used to BE those values, so the
    /// reviewed observations are the same wherever the rows are <c>G(1), G(2)</c>.)
    /// </summary>
    private static Property PDyn() => Prop("P", Body(Tick()));
    /// <summary><c>public G(x) = P</c>.</summary>
    private static Property GReader() => Public("G", Fn(["x"], R("P")));

    /// <summary><c>F(*xs) = 7</c>: a callable that declares parameterized structure (an alias target).</summary>
    private static Property FCollecting()
        => Prop("F", new Algorithm.User(null, L<ParameterPattern>(new CaptureParameterPattern("xs", Kind: ParameterKind.Collecting)),
            L<Expr>(), L<Property>(), new OutputBundle([N(7)])));

    /// <summary>Opens <c>{ public FA = F }</c> under <paramref name="first"/> and <c>{ public FB = F }</c> under <paramref name="second"/> (static aliases); the root's <c>P(f, f) = 0</c> evaluates <c>P(FA, FB)</c>.</summary>
    private static Expr Need04(ScopeCtx first, ScopeCtx second)
    {
        static Property AliasF(string name) => Public(name, new Algorithm.Alias(null, L<Expr>(), L<Property>(), R("F")));
        return Program([OpenBlock(first, [], AliasF("FA")), OpenBlock(second, [], AliasF("FB"))],
            [Prop("P", Fn(["f", "f"], N(0)))], Call("P", R("FA"), R("FB")));
    }

    /// <summary>
    /// CLASSIFICATION PROVENANCE: the source text of every root the front end published for a clean parse in
    /// <see cref="Classified"/>, keyed by that root's identity. A tree the corpus rewrites afterwards (a forced exposure, a
    /// renamed property, a wired parent) is a new object and has no entry, and a host-built tree never has one.
    /// </summary>
    private static readonly ConditionalWeakTable<Algorithm, string> s_classifiedSources = new();

    /// <summary>
    /// The front end's own classification of ordinary source: the root of <c>SourceProvenance.ParseValid(source)</c>, unchanged,
    /// with its source recorded (<see cref="ClassifiedSourceOf"/>). Every such program is judged by Lean's exposure judgment
    /// (<see cref="HostParentCase.JudgesExposure"/>); <c>HostParentDifferentialTests</c> derives that cohort from this record
    /// and checks each record by parsing its source again.
    /// </summary>
    private static Expr Classified(string source)
    {
        var root = SourceProvenance.ParseValid(source).Root;
        s_classifiedSources.Add(root, source);
        return new Expr.AlgorithmExpr(root);
    }

    /// <summary>
    /// The source whose clean elaboration <paramref name="program"/> is, when the corpus built it with
    /// <see cref="Classified"/> and left it unchanged; otherwise null.
    /// </summary>
    internal static string? ClassifiedSourceOf(Expr program)
    {
        _ = s_cases.Value;
        return program is Expr.AlgorithmExpr { Algorithm: var root } && s_classifiedSources.TryGetValue(root, out var source) ? source : null;
    }

    /// <summary>
    /// The tree the front end elaborates for <paramref name="source"/>, which it refuses before the program runs because the
    /// source holds a read that can never pass where it is written (THE NEVER-PASSING READ, owner decision of 2026-12-09,
    /// Option B). Handed to the evaluators as built, it is a host tree: host-built programs keep the run-time check.
    /// </summary>
    private static Expr RefusedSource(string source)
    {
        var parsed = SourceProvenance.ParseAllowingNeverPassingReads(source);
        Assert.NotEmpty(parsed.Diagnostics);
        return new Expr.AlgorithmExpr(parsed.Root);
    }

    /// <summary>
    /// A parsed program with each property named by a dotted declaration path (<c>"F.P"</c>) forced to
    /// <see cref="PropertyExposure.Exported"/>: the tree a wrong exposure analysis, or a host, would hand the
    /// evaluators. The front end's own verdict on it must be local-only.
    /// </summary>
    private static Expr MisExposedSource(string source, params string[] paths)
    {
        Algorithm root = SourceProvenance.ParseValid(source).Root;
        foreach (var path in paths)
            root = ExportedAt(root, path.Split('.'), 0);
        return new Expr.AlgorithmExpr(root);
    }

    /// <summary>
    /// <paramref name="program"/> with the property at the dotted declaration path <paramref name="path"/> renamed
    /// <paramref name="name"/>: a HOST tree whose shape the front end would refuse in source (two providers of one
    /// open level offering one name is a static <c>AmbiguousOpen</c>), handed to both evaluators as built.
    /// </summary>
    private static Expr RenamedSource(Expr program, string path, string name)
        => new Expr.AlgorithmExpr(RenamedAt(((Expr.AlgorithmExpr)program).Algorithm, path.Split('.'), 0, name));

    private static Algorithm RenamedAt(Algorithm algorithm, string[] path, int depth, string name)
    {
        var owner = (Algorithm.User)algorithm;
        var properties = owner.Properties.ToList();
        var index = properties.FindIndex(property => property.Name == path[depth]);
        properties[index] = depth < path.Length - 1
            ? properties[index] with { Value = RenamedAt(properties[index].Value, path, depth + 1, name) }
            : properties[index] with { Name = name };
        return owner with { Properties = properties };
    }

    private static Algorithm ExportedAt(Algorithm algorithm, string[] path, int depth)
    {
        var owner = (Algorithm.User)algorithm;
        var properties = owner.Properties.ToList();
        var index = properties.FindIndex(property => property.Name == path[depth]);
        var selected = properties[index];
        properties[index] = depth < path.Length - 1
            ? selected with { Value = ExportedAt(selected.Value, path, depth + 1) }
            : selected.Exposure == PropertyExposure.LocalOnlyCapturedAncestorParameters
                ? selected with { Exposure = PropertyExposure.Exported, RequiredAncestorParameters = [], CaptureRequirements = null }
                : throw new InvalidOperationException($"{string.Join('.', path)} is not local-only");
        return owner with { Properties = properties };
    }

    // ── Corpus ───────────────────────────────────────────────────────────────────────────────

    private static readonly Lazy<IReadOnlyList<HostParentCase>> s_cases = new(Build);

    /// <summary>Every case, in stable order. The graphs are built once and never mutated.</summary>
    public static IReadOnlyList<HostParentCase> AllCases() => s_cases.Value;

    private static ReadOnlyCollection<HostParentCase> Build()
    {
        var cases = new List<HostParentCase>();
        // Case adds to the comparable partition.
        void Case(string id, string description, Expr program, params string[] watched)
            => cases.Add(new(id, description, program, L(watched)));
        // A comparable case that names a tick builtin or whose run executes tick(), with its REVIEWED count
        // (HostParentCase.ExpectedTickCount; the generator refuses such a case without one, and 0 is a valid count). The
        // count is derived from the case's program and the rules, never read off an engine: one tick per evaluation of a
        // ticking body, and the zero-argument property cache decides how many evaluations a run has (language-rules/
        // evaluator-and-hosting.md § Zero-argument property cache; § The `tick()` diagnostic counter). The comment at each
        // case gives its derivation.
        void Ticking(int ticks, string id, string description, Expr program, params string[] watched)
            => cases.Add(new(id, description, program, L(watched)) { ExpectedTickCount = ticks });

        // HP-01: a host parent's property read through an opened inline block — one declaring binding.
        Case("HP-01a", "host parent property read through an opened block", OpenedThrough(Scope(null, Prop("P", Body(N(7)))), [R("P")]), "P");
        Case("HP-01b", "three reads of one host property share ONE entry", OpenedThrough(Scope(null, Prop("P", Body(N(7)))), [Add(Add(R("P"), R("P")), R("P"))]), "P");
        // One tick: no call owns the host level's P, so it is the one run-scoped binding of that scope object. G(1)'s
        // read evaluates it and G(2)'s read reuses the entry.
        Ticking(1, "HP-01c", "an exported host property is evaluated once per run (both readers get the first evaluation)",
            OpenedThrough(Scope(null, PDyn()), [Call("G", N(1)), Call("G", N(2))], GReader()), "P");
        Case("HP-01d", "a public host property is read by the block like a private one",
            OpenedThrough(Scope(null, Public("P", Body(N(3)))), [Mul(R("P"), N(2))]), "P");

        // HP-02: grandparent lookup and ownership-first resolution.
        {
            var grand = Scope(null, Prop("V", Body(N(1))));
            Case("HP-02a", "a grandparent host level is reached through its parent level",
                OpenedThrough(Scope(grand, Prop("W", Body(N(2)))), [Add(Mul(R("V"), N(10)), R("W"))]), "V", "W");
            Case("HP-02b", "the nearest declaring level wins (parent V shadows grandparent V)",
                OpenedThrough(Scope(Scope(null, Prop("V", Body(N(1)))), Prop("V", Body(N(2)))), [R("V")]), "V");
            Case("HP-02c", "a host level's own property beats its opened provider (ownership before opens)",
                OpenedThrough(ScopeOpening(null, [Block(Namespace(Public("V", Body(N(5)))))], Prop("V", Body(N(2)))), [R("V")]), "V");
            Case("HP-02d", "a grandparent's property beats the parent level's open (the whole owner walk first)",
                OpenedThrough(ScopeOpening(Scope(null, Prop("V", Body(N(1)))), [Block(Namespace(Public("V", Body(N(5)))))]), [R("V")]), "V");
            Case("HP-02e", "a name no level declares falls back to a host level's open provider",
                OpenedThrough(ScopeOpening(Scope(null, Prop("V", Body(N(1)))), [Block(Namespace(Public("U", Body(N(5)))))]), [Add(R("U"), R("V"))]), "U", "V");
            Case("HP-02f", "an undeclared name under a host chain is an unknown name",
                OpenedThrough(Scope(Scope(null, Prop("V", Body(N(1)))), Prop("W", Body(N(2)))), [R("Z")]));
        }

        // HP-03: public open member success, private refusal, structural dot access.
        {
            ScopeCtx Lib() => Scope(null, Prop("M", Namespace(Public("A", Body(N(1))), Prop("B", Body(N(2))))));
            Case("HP-03a", "a block opens a host-declared namespace and reads its PUBLIC member",
                Program([OpenBlock(Lib(), [R("M")], Public("Run", Body(R("A"))))], [], R("Run")), "A");
            Case("HP-03b", "a PRIVATE member is not open-provided (structured refusal)",
                Program([OpenBlock(Lib(), [R("M")], Public("Run", Body(R("B"))))], [], R("Run")));
            Case("HP-03c", "structural dot access selects the declared PRIVATE member of a host namespace",
                OpenedThrough(Lib(), [Add(Dot(R("M"), "B"), Dot(R("M"), "A"))]), "A", "B");
            Case("HP-03d", "a dotted open step through a private member is refused",
                Program([OpenBlock(Scope(null, Prop("M", Namespace(Prop("N", Namespace(Public("K", Body(N(4)))))))), [Dot(R("M"), "N")],
                    Public("Run", Body(R("K"))))], [], R("Run")));
            Case("HP-03e", "a dotted open step through a public member is open-provided",
                Program([OpenBlock(Scope(null, Prop("M", Namespace(Public("N", Namespace(Public("K", Body(N(4)))))))), [Dot(R("M"), "N")],
                    Public("Run", Body(R("K"))))], [], R("Run")), "K");
        }

        // HP-04: shadowing — a block-local property wins over host ancestors and opens.
        Case("HP-04a", "a block property shadows the host parent's property of the same name",
            OpenedThrough(Scope(null, Prop("V", Body(N(1)))), [R("V")], Prop("V", Body(N(3)))), "V");
        Case("HP-04b", "a block property shadows a host level's open provider",
            OpenedThrough(ScopeOpening(null, [Block(Namespace(Public("V", Body(N(9)))))]), [R("V")], Prop("V", Body(N(3)))), "V");
        Case("HP-04c", "a property of the reading body shadows both block and host declarations",
            Program([OpenBlock(Scope(null, Prop("V", Body(N(1)))), [], Public("Run", BodyWith([Prop("V", Body(N(4)))], R("V"))), Prop("V", Body(N(3))))], [], R("Run")),
            "V");

        // HP-05: ScopeCtx.Parameters and a local-only captured member.
        {
            ScopeCtx Captured() => new(null, L<Expr>(), L(Local("P", Body(Tick()), "x")), L("x"));
            // A local-only host property has no declaring activation and keys on the access binding context. Two ticks:
            // G(1) and G(2) are two contexts, each evaluating P. One tick: both reads of P are in the one call G2(3).
            Ticking(2, "HP-05a", "an unactivated local-only host property keys on the ACCESS context: one entry per G call",
                OpenedThrough(Captured(), [Call("G", N(1)), Call("G", N(2))], GReader()), "P");
            Ticking(1, "HP-05b", "two reads within ONE access context share the local-only entry",
                OpenedThrough(Captured(), [Call("G2", N(3))], Public("G2", Fn(["x"], Add(R("P"), R("P"))))), "P");
            Case("HP-05c", "a host level's Parameters take no part in property lookup (the name stays unknown)",
                OpenedThrough(new ScopeCtx(null, L<Expr>(), L<Property>(), L("x")), [R("x")]));

            // Accessibility (K1-08) of a local-only member whose required input `x` a HOST level
            // names in its Parameters (the nearest-owner walk stops there, at an unactivated level)
            // versus the same member with no level naming `x` (the walk finds no owner), through
            // structural dot access and through `open`, by name and by explicit owner depth.
            static ScopeCtx Requiring(bool hostNamesX, Property member)
                => new(null, L<Expr>(), L(Prop("M", Namespace(member))), hostNamesX ? L("x") : L<string>());
            static Property LocalL() => new("L", Body(X("x")), IsPublic: true, PropertyExposure.LocalOnlyCapturedAncestorParameters)
                { RequiredAncestorParameters = L("x") };
            static Property DepthL() => LocalL() with { CaptureRequirements = L(new CapturedParameterRequirement("x", 1)) };
            foreach (var (suffix, hostNamesX, member, description) in new[]
            {
                ("d", true, (Func<Property>)LocalL, "named by the host level's Parameters"),
                ("e", false, (Func<Property>)LocalL, "named by no level"),
                ("f", true, (Func<Property>)DepthL, "required at owner depth 1, the host level naming it"),
                ("g", false, (Func<Property>)DepthL, "required at owner depth 1, the host level NOT naming it"),
            })
            {
                Case($"HP-05{suffix}", $"structural access M.L to a local-only member whose input x is {description}",
                    OpenedThrough(Requiring(hostNamesX, member()), [Call("G", N(1))], Public("G", Fn(["x"], Dot(R("M"), "L")))));
            }

            Case("HP-05h", "open access to a local-only member whose input x is named by the host level's Parameters",
                Program([OpenBlock(Requiring(true, LocalL()), [R("M")], Public("Run", Body(Call("G", N(1)))), Public("G", Fn(["x"], R("L"))))], [], R("Run")));
            Case("HP-05i", "open access to a local-only member whose input x is named by no level",
                Program([OpenBlock(Requiring(false, LocalL()), [R("M")], Public("Run", Body(Call("G", N(1)))), Public("G", Fn(["x"], R("L"))))], [], R("Run")));

            // KL-04: ABSENT exact-owner metadata versus an explicitly EMPTY list on one member that names
            // an input no level binds. Absent, access falls back to the names' nearest owners and is
            // refused; an empty list requires no owner and accepts. The encoding must keep them apart.
            static Property Unowned(IReadOnlyList<CapturedParameterRequirement>? owners)
                => new("L", Body(N(7)), IsPublic: true, PropertyExposure.LocalOnlyCapturedAncestorParameters)
                    { RequiredAncestorParameters = L("absent"), CaptureRequirements = owners };
            Case("HP-05j", "structural access Box.L to a local-only member naming an unbound input, exact owners ABSENT",
                Program([], [Prop("Box", Namespace(Unowned(null)))], Dot(R("Box"), "L")));
            Case("HP-05k", "structural access Box.L to a local-only member naming an unbound input, exact owners EMPTY",
                Program([], [Prop("Box", Namespace(Unowned(L<CapturedParameterRequirement>())))], Dot(R("Box"), "L")));
        }

        // HP-06: repeated reads, P() then P — Q-37 / CACHE-PUB-1 key agreement.
        {
            // One tick: H(1)'s P() is the one evaluation; it finds the entry empty and establishes it, and G(2) reuses it.
            Ticking(1, "HP-06a", "CACHE-PUB-1: H(x) = P() establishes the empty entry; the later read reuses it",
                OpenedThrough(Scope(null, PDyn()), [Call("H", N(1)), Call("G", N(2))], Public("H", Fn(["x"], Call("P"))), GReader()), "P");
            // Two ticks: G(1)'s read evaluates P and publishes it, H(2)'s P() is a fresh evaluation that replaces
            // nothing, and G(3) reuses the entry.
            Ticking(2, "HP-06b", "an established entry is never replaced by a later fresh P()",
                OpenedThrough(Scope(null, PDyn()), [Call("G", N(1)), Call("H", N(2)), Call("G", N(3))], Public("H", Fn(["x"], Call("P"))), GReader()), "P");
            // Q-37 through a host binding: P = K(tick()); K(1) = G(0) + 100; K(n) = 1; G(x) = P. G(1)'s
            // read owns P's key (tick 1), the nested G(0) read is re-entrant (tick 2: 1, unpublished),
            // the owner publishes 101, which G(5) reuses. Two ticks: the owner's evaluation and the re-entrant one, each
            // demanding its tick() argument once. HP-06d's owner is H(1)'s explicit P() instead: the same two evaluations.
            var family = new Algorithm.Conditional(null, L<Expr>(), L(
                new CondBranch(new Pattern.LitInt(1), Body(Add(Call("G", N(0)), N(100)))),
                new CondBranch(new Pattern.Bind("n"), Body(N(1)))));
            ScopeCtx Recursive() => Scope(null, Prop("P", Body(Call("K", Tick()))), Prop("K", family), GReader());
            Ticking(2, "HP-06c", "Q-37: the outermost read owns the entry, the re-entrant read publishes nothing",
                OpenedThrough(Recursive(), [Call("G", N(1)), Call("G", N(5))]), "P");
            Ticking(2, "HP-06d", "Q-37 with the owning access an explicit P() (CACHE-PUB-1)",
                OpenedThrough(Recursive(), [Call("H", N(1)), Call("G", N(5))], Public("H", Fn(["x"], Call("P")))), "P");
        }

        // HP-07: activation-local results of two independent enclosing calls (D1/D2 controls).
        {
            ScopeCtx Activations() => Scope(null, Public("F", FnWith(["x"],
                [Local("L", Body(Mul(X("x"), N(10))), "x"), Local("M", Body(Add(R("L"), N(1))), "x")], R("M"))));
            Case("HP-07a", "two calls of a host-declared F keep their own local-only L and M entries",
                OpenedThrough(Activations(), [Call("F", N(1)), Call("F", N(2))]), "L", "M");
            Case("HP-07b", "repeated calls with one argument still bind fresh activations (D2)",
                OpenedThrough(Activations(), [Add(Call("F", N(1)), Call("F", N(1)))]), "L", "M");
        }

        // HP-08: separately created host levels never alias, however their content is shared.
        {
            // Two ticks in each of HP-08a…e: a host level is an owner only by being the same object, so RunA's G(1) and
            // RunB's G(2) read P under two owners, and each owner evaluates its P once.
            Ticking(2, "HP-08a", "two fresh equal host levels, each with its own P: two owners",
                OpenedTwo(Scope(null, PDyn()), Call("G", N(1)), Scope(null, PDyn()), Call("G", N(2))), "P");
            var shared = PDyn();
            Ticking(2, "HP-08b", "ONE Property object declared by two distinct host levels: two owners (former 5b shape)",
                OpenedTwo(Scope(null, shared), Call("G", N(1)), Scope(null, shared), Call("G", N(2))), "P");
            var list = L(PDyn());
            Ticking(2, "HP-08c", "two distinct host levels sharing ONE property list: two owners",
                OpenedTwo(new ScopeCtx(null, L<Expr>(), list), Call("G", N(1)), new ScopeCtx(null, L<Expr>(), list), Call("G", N(2))), "P");
            var original = Scope(null, PDyn());
            Ticking(2, "HP-08d", "a record `with` copy of a host level is another owner",
                OpenedTwo(original, Call("G", N(1)), original with { }, Call("G", N(2))), "P");
            var grand = Scope(null, PDyn());
            Ticking(2, "HP-08e", "distinct parent objects over record-equal grandparents (copies) keep two owners",
                OpenedTwo(Scope(grand), Call("G", N(1)), Scope(grand with { }), Call("G", N(2))), "P");
            Case("HP-08f", "two distinct host levels with distinct declarations of different values",
                OpenedTwo(Scope(null, Prop("P", Body(N(10)))), Call("G", N(1)), Scope(null, Prop("P", Body(N(20)))), Call("G", N(2))), "P");

            // NEED-04 beyond the cache (O6-17): P(f, f) = 0 binds ONE callable, so P(FA, FB) over the
            // aliases FA/FB of a host-declared F(*xs) accepts only when both reach ONE host declaring
            // scope; distinct host objects are distinct callables whatever their content.
            var fShared = FCollecting();
            var fList = L(FCollecting());
            var fOriginal = Scope(null, FCollecting());
            Case("HP-08g", "NEED-04: F from two fresh equal host levels is two callables", Need04(Scope(null, FCollecting()), Scope(null, FCollecting())));
            Case("HP-08h", "NEED-04: one F Property in two distinct host levels is two callables", Need04(Scope(null, fShared), Scope(null, fShared)));
            Case("HP-08i", "NEED-04: one property list in two distinct host levels is two callables",
                Need04(new ScopeCtx(null, L<Expr>(), fList), new ScopeCtx(null, L<Expr>(), fList)));
            Case("HP-08j", "NEED-04: a record `with` copy of the host level is another callable scope", Need04(fOriginal, fOriginal with { }));

            // O6-10: ONE property list declared by an ownerless host level AND by an evaluator-owned
            // open block. RunA reads G (and so P) through the host level; the root's G(2) reaches the
            // owned block's G. Two declaring owners, two entries. Two ticks: each owner evaluates its P once.
            var both = L(PDyn(), GReader());
            Ticking(2, "HP-08k", "a host level and an evaluator-owned block declaring ONE property list are two owners",
                Program([OpenBlock(new ScopeCtx(null, L<Expr>(), both), [], Public("RunA", Body(Call("G", N(1))))),
                         Block(new Algorithm.User(null, L<ParameterPattern>(), L<Expr>(), both, OutputBundle.Empty))],
                    [], R("RunA"), Call("G", N(2))), "P");
        }

        // HP-09: the SAME host level object opened from two places is one owner.
        {
            // One tick in each of HP-09a…c: both G calls read P under the one host object that declares it, so the
            // first read evaluates P and the second reuses the entry.
            var same = Scope(null, PDyn());
            Ticking(1, "HP-09a", "one host level object opened by two blocks: one owner, one entry",
                OpenedTwo(same, Call("G", N(1)), same, Call("G", N(2))), "P");
            var grand = Scope(null, PDyn());
            Ticking(1, "HP-09b", "one grandparent object reached through two distinct children: one owner",
                OpenedTwo(Scope(grand, Prop("W", Body(N(1)))), Call("G", N(1)), Scope(grand, Prop("W", Body(N(2)))), Call("G", N(2))), "P");
            var block = OpenBlock(Scope(null, PDyn()), [], Public("Run", Body(Call("G", N(1)), Call("G", N(2)))), GReader());
            Ticking(1, "HP-09c", "one opened block object listed twice in one open list is one provider",
                Program([block, block], [], R("Run")), "P");
            var one = Scope(null, FCollecting());
            Case("HP-09d", "NEED-04: F reached through ONE host level object twice is one callable", Need04(one, one));
        }

        // HP-10: nested parents, nested open providers, structural/dot lookup.
        {
            var lib = Scope(null, Prop("Lib", Namespace(Public("N", Namespace(Public("K", Body(N(4))))))));
            Case("HP-10a", "a block opens a dotted path into a host-declared namespace",
                Program([OpenBlock(lib, [Dot(R("Lib"), "N")], Public("Run", Body(R("K"))))], [], R("Run")), "K");
            var inner = OpenBlock(Scope(null, Prop("Z", Body(N(5)))), [], Public("Z2", Body(Add(R("Z"), N(1)))));
            Case("HP-10b", "a block's own open target is another block with ITS OWN pre-wired parent",
                Program([OpenBlock(Scope(null, Prop("Y", Body(N(100)))), [inner], Public("Run", Body(Add(R("Z2"), R("Y")))))], [], R("Run")), "Z", "Z2", "Y");
            Case("HP-10c", "structural member access into a host-declared object",
                OpenedThrough(Scope(null, Prop("Obj", Namespace(Public("A", Body(N(2))), Prop("B", Body(N(3)))))), [Add(Dot(R("Obj"), "A"), Dot(R("Obj"), "B"))]), "A", "B");
            Case("HP-10d", "a host level's own open target supplies a name to the block",
                OpenedThrough(ScopeOpening(null, [Block(Namespace(Public("Q", Body(N(8)))))]), [R("Q")]), "Q");
            Case("HP-10e", "a member of a member through a two-level host chain",
                OpenedThrough(Scope(Scope(null, Prop("Outer", Namespace(Public("Mid", Namespace(Public("Leaf", Body(N(6)))))))), Prop("W", Body(N(1)))),
                    [Add(Dot(Dot(R("Outer"), "Mid"), "Leaf"), R("W"))]), "Leaf", "W");
            Expr diamond = N(1);
            for (var i = 0; i < 12; i++) diamond = Add(diamond, diamond);
            Case("HP-10f", "a shared expression diamond in a host parent uses compact Lean let terms",
                OpenedThrough(Scope(null, Prop("P", Body(diamond))), [R("P")]), "P");
            // The large shared body activates compact printing. The SAME witness P body in two
            // scopes must still resolve/cache under each context; term sharing cannot merge owners. Two ticks: the two
            // host levels are two owners of P, each evaluating it once; Large is never read.
            var dynamic = PDyn();
            var unused = Prop("Large", Body(diamond));
            Ticking(2, "HP-10g", "compact terms keep the declaring contexts of shared host properties distinct",
                OpenedTwo(Scope(null, dynamic, unused), Call("G", N(1)),
                    Scope(null, dynamic, unused), Call("G", N(2))), "P", "Large");
            Expr spreadSpine = N(1);
            Expr joinSpine = N(1);
            for (var i = 0; i <= EvaluationLimits.MaxSupportedAstDepth; i++)
            {
                spreadSpine = new Expr.SequenceSpread(spreadSpine);
                joinSpine = new Expr.SequenceConstruct(joinSpine, new Expr.EmptySequence(0));
            }
            Case("HP-10h", "an evaluator-accepted spread spine beyond recursive depth uses iterative compact printing",
                OpenedThrough(Scope(null, Prop("P", Body(spreadSpine))), [R("P")]), "P");
            Case("HP-10i", "an evaluator-accepted join spine preserves the non-spread empty-leaf rule",
                OpenedThrough(Scope(null, Prop("P", Body(joinSpine))), [R("P")]), "P");
        }

        // HP-11: host-built static aliases and alias chains resolve in their DECLARING namespace.
        {
            static Property Inc(int delta) => Prop("Inc", Fn(["x"], Add(X("x"), N(delta))));
            static Property AliasOf(string name, string target) => Prop(name, new Algorithm.Alias(null, L<Expr>(), L<Property>(), R(target)));
            Case("HP-11a", "a host-declared static alias calls its target", OpenedThrough(Scope(null, Inc(1), AliasOf("A", "Inc")), [Call("A", N(5))]));
            Case("HP-11b", "a host alias chain B -> A -> Inc", OpenedThrough(Scope(null, Inc(1), AliasOf("A", "Inc"), AliasOf("B", "A")), [Call("B", N(5))]));
            Case("HP-11c", "a host alias resolves its target in the HOST scope, never the block's shadowing Inc",
                OpenedThrough(Scope(null, Inc(1), AliasOf("A", "Inc")), [Add(Call("A", N(5)), Call("Inc", N(5)))], Inc(100)));
            Case("HP-11d", "a block alias over a host-declared target", OpenedThrough(Scope(null, Inc(1)), [Call("A2", N(5))], AliasOf("A2", "Inc")));
            Case("HP-11e", "an alias in a grandparent level through a member path", OpenedThrough(
                Scope(Scope(null, Prop("M", Namespace(Public("Twice", Fn(["x"], Mul(X("x"), N(2))))))), Prop("T", new Algorithm.Alias(null, L<Expr>(), L<Property>(), Dot(R("M"), "Twice")))),
                [Call("T", N(21))]));
        }

        // HP-12: runtime callable-projection aliases `A = R.Algorithm` declared in a host parent.
        {
            static Property[] Members(bool parameterized) =>
            [
                Prop("F", parameterized ? Fn(["v"], Add(X("v"), N(1))) : Body(N(7))),
                Prop("Capture", new Algorithm.User(null, L<ParameterPattern>(new CaptureParameterPattern("op", Kind: ParameterKind.Meta)), L<Expr>(), L<Property>(), new OutputBundle([X("op")]))),
                Prop("R", Body(parameterized ? Call("Capture", Call("F", N(1))) : Call("Capture", Call("F")))),
                Prop("A", new Algorithm.Alias(null, L<Expr>(), L<Property>(), Dot(R("R"), "Algorithm")) { HasRuntimeTarget = true }),
            ];
            Case("HP-12a", "D4 terminal fallback: a zero-parameter target keeps ordinary-property semantics (A, A(), A, A())",
                OpenedThrough(Scope(null, Members(parameterized: false)), [R("A"), Call("A"), R("A"), Call("A")]), "A", "R", "F");
            Case("HP-12b", "D3 parameterized forwarding: A(args) is a fresh call of the projected F",
                OpenedThrough(Scope(null, Members(parameterized: true)), [Call("A", N(5)), Call("A", N(10))]), "A", "R");
            var list = L(Members(parameterized: false));
            var one = new ScopeCtx(null, L<Expr>(), list);
            Case("HP-12c", "one host object opened twice shares the alias's declaring namespace (HOST-ALIAS-R14)",
                OpenedTwo(one, R("A"), one, Call("A"), static () => []), "A", "R", "F");
            Case("HP-12d", "record-equal host objects sharing the member list keep one namespace each (HOST-ALIAS-R14)",
                OpenedTwo(one, R("A"), new ScopeCtx(null, L<Expr>(), list), Call("A"), static () => []), "A", "R", "F");
        }

        // HP-13: user / conditional / alias algorithms carrying pre-wired parents on every route.
        {
            var decoy = Scope(null, Prop("V", Body(N(99))), Prop("Inc", Fn(["x"], Add(X("x"), N(100)))));
            var host = Scope(null, Prop("V", Body(N(1))), Prop("Inc", Fn(["x"], Add(X("x"), N(1)))));
            var family = new Algorithm.Conditional(decoy, L<Expr>(), L(new CondBranch(new Pattern.LitInt(0), Body(R("V"))),
                new CondBranch(new Pattern.Bind("n"), Body(Add(X("n"), R("V"))))));
            Case("HP-13a", "a host property whose CONDITIONAL value carries its own parent: lookup wiring replaces it",
                OpenedThrough(new ScopeCtx(null, L<Expr>(), L([.. host.Properties, Prop("K", family)])), [Call("K", N(0)), Call("K", N(5))]), "V");
            var alias = new Algorithm.Alias(decoy, L<Expr>(), L<Property>(), R("Inc"));
            Case("HP-13b", "a host property whose ALIAS value carries its own parent: lookup wiring replaces it",
                OpenedThrough(new ScopeCtx(null, L<Expr>(), L([.. host.Properties, Prop("A", alias)])), [Call("A", N(1))]));
            Case("HP-13c", "a pre-wired CONDITIONAL as an open target is refused when a lookup reaches it",
                Program([Block(new Algorithm.Conditional(host, L<Expr>(), L(new CondBranch(new Pattern.LitInt(0), Body(N(1))))))], [], R("Z")));
            Case("HP-13d", "a pre-wired ALIAS as an open target is refused when a lookup reaches it",
                Program([Block(new Algorithm.Alias(host, L<Expr>(), L<Property>(), R("Inc")))], [], R("Z")));
            Case("HP-13e", "a pre-wired PROGRAM ROOT is wired under the prelude: its host parent is replaced",
                Block(new Algorithm.User(host, L<ParameterPattern>(), L<Expr>(), L<Property>(), new OutputBundle([R("V")]))));
            Case("HP-13f", "a pre-wired inline block in VALUE position is wired to its caller",
                OpenedThrough(host, [Block(new Algorithm.User(decoy, L<ParameterPattern>(), L<Expr>(), L<Property>(), new OutputBundle([R("V")])))]), "V");
            Case("HP-13g", "a pre-wired inline CALLEE is wired to its caller",
                OpenedThrough(host, [Call(Block(new Algorithm.User(decoy, L<ParameterPattern>(new CaptureParameterPattern("y")), L<Expr>(), L<Property>(),
                    new OutputBundle([Add(X("y"), R("V"))]))), N(3))]), "V");
            Case("HP-13h", "a pre-wired inline CONDITIONAL callee is wired to its caller",
                OpenedThrough(host, [Call(Block(family), N(0))]), "V");
            Case("HP-13i", "a pre-wired inline ALIAS callee resolves its target from the caller",
                OpenedThrough(host, [Call(Block(alias), N(2))]));
            Case("HP-13j", "a pre-wired property value of the BLOCK itself is replaced by the block's wiring",
                OpenedThrough(host, [R("U")], Prop("U", new Algorithm.User(decoy, L<ParameterPattern>(), L<Expr>(), L<Property>(), new OutputBundle([R("V")])))), "U", "V");
            Case("HP-13k", "a structural receiver block with a pre-wired parent is wired to its caller",
                OpenedThrough(host, [Dot(Block(new Algorithm.User(decoy, L<ParameterPattern>(), L<Expr>(), L(Public("W", Body(R("V")))), OutputBundle.Empty)), "W")]), "W", "V");
            var module = new Algorithm.User(decoy, L<ParameterPattern>(), L<Expr>(),
                L(Public("Run", Body(R("V")))), OutputBundle.Empty) { IsModuleElaborated = true };
            Case("HP-13l", "an explicitly wired module open preserves its host root instead of taking the caller's V",
                Program([Block(module)], [Prop("V", Body(N(1)))], R("Run")));
            var preludeModule = new Algorithm.User(Scope(null, Prop("count", Fn(["x"], N(99)))),
                L<ParameterPattern>(), L<Expr>(), L<Property>(), new OutputBundle([Call("count", new Expr.ListLiteral([]))]))
                { IsModuleElaborated = true };
            Case("HP-13m", "a module property roots at the supplied host chain, which has no implicit prelude count",
                OpenedThrough(Scope(null, Prop("M", preludeModule)), [R("M")]), "M");
        }

        // HP-14: the HOST-LEAN-O6 shapes. HP-14b was the one known divergence (O6-18: an EMPTY host level has
        // no declaration to carry a per-object identity) until HOST-LEAN-O6 gave every host level its object's
        // Lean host-scope token; HP-14d was one until HOST-NESTED-1 (OD-1(a)) made C# key host ANCESTORS by
        // reference too. Both are ordinary comparable cases now.
        {
            var member = Public("F", Body(N(7)));
            var provider = new Algorithm.User(Scope(null), L<ParameterPattern>(), L<Expr>(), L(member), OutputBundle.Empty);
            var empty = Scope(null);
            Case("HP-14a", "control: one declaration opened twice under ONE empty host level object is one provider",
                Program([Block(provider with { Parent = empty }), Block(provider with { Parent = empty })], [], R("F")), "F");
            Case("HP-14b", "Q-19: one declaration opened twice under two DISTINCT empty host level objects is two providers",
                Program([Block(provider with { Parent = Scope(null) }), Block(provider with { Parent = Scope(null) })], [], R("F")), "F");

            // O6-11x: an evaluator-owned Q nested under two record-equal host levels sharing ONE list.
            // Two ticks in HP-14c and HP-14d: only S ticks, each host level object is an owner of its S and evaluates it
            // once (G's row S), and that level's P.Q reads the same entry.
            static Property[] Nested() => [Prop("S", Body(Tick())), Prop("P", Namespace(Public("Q", Body(R("S")))))];
            static Property[] Reader() => [Public("G", Fn(["x"], R("S"), Dot(R("P"), "Q")))];
            Ticking(2, "HP-14c", "control: fresh host levels with their own nested declarations keep (S, P.Q) per level",
                OpenedTwo(Scope(null, Nested()), Call("G", N(1)), Scope(null, Nested()), Call("G", N(2)), Reader), "S", "Q");
            // HOST-NESTED-1: C# formerly keyed this passed-through host level structurally and observed
            // S[S[1, 1], S[2, 1]]; with every host ancestor keyed by reference it agrees with the
            // per-object encoding.
            var sharedList = L(Nested());
            Ticking(2, "HP-14d", "an owned Q nested under two record-equal host levels that share ONE property list keeps (S, P.Q) per level",
                OpenedTwo(new ScopeCtx(null, L<Expr>(), sharedList), Call("G", N(1)), new ScopeCtx(null, L<Expr>(), sharedList), Call("G", N(2)), Reader),
                "S", "Q");

            // HOST-LEAN-O6: identity that ONLY an empty host ANCESTOR distinguishes. One evaluator-owned
            // declaration (`with` copies of one block) is pre-wired under two empty host levels, each opened
            // by its own wrapper namespace (so no name is ambiguous). The owners, callables and alias cells
            // under the two levels differ only in that ancestor's object identity — no property, list or
            // declaration tells them apart in C#. The encoder also qualifies owned property ids by
            // host ancestry; the direct Lean guards isolate omission of the ancestor token itself.
            static Expr Wrapper(Algorithm.User block, ScopeCtx parent, params Property[] members)
                => Block(new Algorithm.User(null, L<ParameterPattern>(), L(Block(block with { Parent = parent })), L(members), OutputBundle.Empty));
            var dynamicBlock = Namespace(PDyn(), GReader());
            Expr Cache(ScopeCtx first, ScopeCtx second)
                => Program([Wrapper(dynamicBlock, first, Public("RunA", Body(Call("G", N(1))))),
                            Wrapper(dynamicBlock, second, Public("RunB", Body(Call("G", N(2)))))], [], R("RunA"), R("RunB"));
            // Every host ancestor counts by its object. Two ticks: P under two empty host levels is two owners, each
            // evaluating it once. One tick: under the one empty host level it is one owner, and RunB's G(2) reuses the entry.
            Ticking(2, "HP-14e", "an owned P under two DISTINCT empty host ancestors is two cache owners (one evaluation per owner)",
                Cache(Scope(null), Scope(null)), "P");
            var oneEmpty = Scope(null);
            Ticking(1, "HP-14f", "control: the owned P under ONE empty host ancestor object reached twice is one cache owner",
                Cache(oneEmpty, oneEmpty), "P");

            var callableBlock = Namespace(FCollecting() with { IsPublic = true });
            static Property AliasTo(string name, string target) => Public(name, new Algorithm.Alias(null, L<Expr>(), L<Property>(), R(target)));
            Expr Need04Ancestors(ScopeCtx first, ScopeCtx second)
                => Program([Wrapper(callableBlock, first, AliasTo("FA", "F")), Wrapper(callableBlock, second, AliasTo("FB", "F"))],
                    [Prop("P", Fn(["f", "f"], N(0)))], Call("P", R("FA"), R("FB")));
            Case("HP-14g", "NEED-04: one F declaration under two DISTINCT empty host ancestors is two callables",
                Need04Ancestors(Scope(null), Scope(null)));
            Case("HP-14h", "NEED-04 control: one F declaration under ONE empty host ancestor object is one callable",
                Need04Ancestors(oneEmpty, oneEmpty));

            // A runtime alias `A = R.Algorithm` projects F through its BINDING CELL, keyed by the alias's
            // declaring chain. Distinct empty ancestors keep two cells, so FA and FB project two callables
            // (NEED-04 refuses P(FA, FB)); a cell shared across the two ancestors would project the first
            // ancestor's F twice and accept.
            var projectingBlock = Namespace(
                Prop("F", Fn(["v"], Add(X("v"), N(1)))),
                Prop("Capture", new Algorithm.User(null, L<ParameterPattern>(new CaptureParameterPattern("op", Kind: ParameterKind.Meta)), L<Expr>(), L<Property>(), new OutputBundle([X("op")]))),
                Prop("R", Body(Call("Capture", Call("F", N(1))))),
                Public("A", new Algorithm.Alias(null, L<Expr>(), L<Property>(), Dot(R("R"), "Algorithm")) { HasRuntimeTarget = true }));
            Expr AliasAncestors(ScopeCtx first, ScopeCtx second)
                => Program([Wrapper(projectingBlock, first, AliasTo("FA", "A")), Wrapper(projectingBlock, second, AliasTo("FB", "A"))],
                    [Prop("P", Fn(["f", "f"], N(0)))], Call("P", R("FA"), R("FB")));
            Case("HP-14i", "runtime alias cells under two DISTINCT empty host ancestors project two callables (NEED-04 refuses)",
                AliasAncestors(Scope(null), Scope(null)));
            Case("HP-14j", "control: runtime alias cells under ONE empty host ancestor object project one callable",
                AliasAncestors(oneEmpty, oneEmpty));

            // One declaration, one written declaration (the one declaration rule): a host copy whose
            // opens or property list is built again with the same contents is the same declaration and
            // the same declaring scope, whatever objects hold its lists.
            Expr Need04Views(Algorithm.User first, Algorithm.User second)
                => Program([Wrapper(first, oneEmpty, AliasTo("FA", "F")), Wrapper(second, oneEmpty, AliasTo("FB", "F"))],
                    [Prop("P", Fn(["f", "f"], N(0)))], Call("P", R("FA"), R("FB")));
            Case("HP-14k", "NEED-04: a copy whose nonempty property list is rebuilt alike is the same declaring scope (one callable)",
                Need04Views(callableBlock, callableBlock with { Properties = L(callableBlock.Properties.ToArray()) }));
            var open = Block(Namespace(Public("Unused", Body(N(3)))));
            var withOpen = callableBlock with { Opens = L(open) };
            Case("HP-14l", "NEED-04: a copy whose nonempty opens list is rebuilt alike is the same declaring scope (one callable)",
                Need04Views(withOpen, withOpen with { Opens = L(open) }));
            Case("HP-14m", "NEED-04 control: copied empty opens lists keep equivalent owned scopes",
                Need04Views(callableBlock, callableBlock with { Opens = L<Expr>() }));
            var replacedProperties = callableBlock with { Properties = L(callableBlock.Properties.ToArray()) };
            Case("HP-14n", "NEED-04: replacing a callable's OWN lists preserves its declaration identity",
                Program([], [Prop("P", Fn(["f", "f"], N(0)))],
                    Call("P", Block(callableBlock), Block(replacedProperties))));
            var holder = Namespace(Public("Lib", Namespace(Public("F", Body(N(7)))))) with { Parent = oneEmpty };
            Expr Providers(Algorithm.User second)
                => Program([Dot(R("A"), "Lib"), Dot(R("B"), "Lib")],
                    [Prop("A", holder), Prop("B", second)], R("F"));
            Case("HP-14o", "Q-19: providers under a holder and its copy with a property list rebuilt alike are one provider (7)",
                Providers(holder with { Properties = L(holder.Properties.ToArray()) }));
            Case("HP-14p", "Q-19 control: providers under equivalent owned reconstructions share identity",
                Providers(holder with { }));

            Expr LiteralAliases(bool sameComponents)
            {
                var host = Scope(null, Prop("F", Body(N(7))),
                    Prop("Capture", new Algorithm.User(null, L<ParameterPattern>(new CaptureParameterPattern("op", Kind: ParameterKind.Meta)),
                        L<Expr>(), L<Property>(), new OutputBundle([X("op")]))),
                    Prop("R", Body(Call("Capture", Call("F")))));
                var literal = new Algorithm.Alias(null, L<Expr>(), L<Property>(), Dot(R("R"), "Algorithm")) { HasRuntimeTarget = true };
                var opens = L(Block(Namespace(Public("Unused", Body(N(3))))));
                // Distinct declarations, no properties in either owned parent: a shared literal's alias key must
                // retain each parent's declaration directly, without a binding id, whether or not the two parents
                // share their opens list object (THE ONE DECLARATION RULE: list storage is no key).
                var first = new Algorithm.User(host, L<ParameterPattern>(), opens, L<Property>(), new OutputBundle([Block(literal)]));
                var second = new Algorithm.User(host, L<ParameterPattern>(), sameComponents ? opens : L(opens.ToArray()),
                    L<Property>(), new OutputBundle([Block(literal)]));
                // Value-position blocks wire to their caller. Supply the target through that
                // caller too; the pre-wired host edge remains part of the encoded input graph.
                return Program([], host.Properties.ToArray(), Block(first), Block(second));
            }
            Case("HP-14q", "shared runtime alias literal under property-free owned parents with distinct opens lists",
                LiteralAliases(false), "R", "F");
            Case("HP-14r", "shared runtime alias literal under property-free owned parents sharing their opens list: two declarations, keyed apart as in HP-14q",
                LiteralAliases(true), "R", "F");

            // FG-I1: one declaration under an identified and under an anonymous level. One block object
            // is an inline `open` target (wired under the root's anonymous level) and a property
            // (wired under the identified root), so the two reaches of `F` are one declaration, equal
            // block levels, and a MIXED parent pair: the outside of Lean's provenance domain.
            Expr SharedAcrossPresence()
            {
                var block = Namespace(Public("F", Fn(["x"], X("x"))));
                return Program([Block(block)], [Public("N", block), Prop("P", Fn(["f", "f", "f"], N(0)))],
                    Call("P", R("F"), Dot(R("N"), "F"), R("F")));
            }
            Case("HP-14s", "NEED-04: one shared block as an open target and a property is two callables",
                SharedAcrossPresence());

            // FG-I1: the same block pre-wired under two ownerless host levels and left unwired once: three
            // chains of EQUAL depth, so activations cannot refuse the pair. In Lean only the printed
            // fallback separates the identified from the anonymous outer level (`equalDepthFork`).
            Expr EqualDepthFork()
            {
                var block = Namespace(Public("F", Fn(["x"], X("x"))));
                static Property Opener(string name, Algorithm opened) => Public(name, new Algorithm.User(null,
                    L<ParameterPattern>(), L(Block(opened)),
                    L(Public("G", new Algorithm.Alias(null, L<Expr>(), L<Property>(), R("F")))), OutputBundle.Empty));
                return Program([],
                    [Opener("P", block with { Parent = Scope(null) }), Opener("Q", block),
                     Opener("R", block with { Parent = Scope(null) }), Prop("Same", Fn(["f", "f", "f"], N(0)))],
                    Call("Same", Dot(R("P"), "G"), Dot(R("Q"), "G"), Dot(R("R"), "G")));
            }
            Case("HP-14t", "NEED-04: one block under two host levels and the prelude, at one depth, is three callables",
                EqualDepthFork());

            // Q-19 under the runtime declaration index (November 2026): ONE declaration reached under two
            // DISTINCT empty host levels, interleaved with another declaration and a repeat of the first
            // level. Only reaches of one declaration are compared; the repeat is the first reach's provider,
            // while the second level's reach stays its own, so F is ambiguous. Under ONE level object the
            // three reaches are one provider beside G's.
            Expr Interleaved(ScopeCtx first, ScopeCtx second)
                => Program([Block(provider with { Parent = first }), Block(Namespace(Public("G", Body(N(9))))),
                            Block(provider with { Parent = second }), Block(provider with { Parent = first })],
                    [], Add(R("F"), R("G")));
            Case("HP-14u", "Q-19: one declaration under two DISTINCT empty host levels, interleaved with another provider and a repeat, stays two providers",
                Interleaved(Scope(null), Scope(null)));
            Case("HP-14v", "Q-19 control: the same interleaving under ONE empty host level object is one provider of F",
                Interleaved(oneEmpty, oneEmpty), "F", "G");
        }

        // HP-15: DECON-CACHE-2 — parsed assignment deconstructions transformed with public record copies
        // (no pre-wired parents). The C# routes run the shared-bind memo, which Lean does not have, so
        // agreement pins that the memo serves exactly the ordinary helper's value: a target helper copied
        // over ANOTHER argument (H04/H05), a copy whose unpacking pattern CHANGED under its retained group
        // token (V05/V06), and a copy reading a LOCALLY shadowing source (V07). Both read orders.
        // Since the algorithm body rule (owner decision of 2026-12-08, option 4), HP-15a…e are refused before
        // evaluation in both engines: each `with` copy changes a written body (H04/H05 the target body's output row,
        // V05/V06 the helper's parameters, V07 the hoisted source's output rows) and keeps its declaration. Until then
        // both engines returned S[7, 1], S[1, 7], S[1, L[1]], S[L[1], 1] and S[1, 7]. HP-15f…j are the same
        // transformations with each changed algorithm constructed anew (the witnesses' `-NEW` twins), and keep those
        // values.
        Case("HP-15a", "a deconstruction helper copied over another argument, copy read first (H04)",
            DeconstructionMemoEligibilityTests.HostWitness("H04"), "a", "c");
        Case("HP-15b", "a deconstruction helper copied over another argument, original read first (H05)",
            DeconstructionMemoEligibilityTests.HostWitness("H05"), "a", "c");
        Case("HP-15c", "a deconstruction helper copy with a changed unpacking pattern, copy read first (V05)",
            DeconstructionMemoEligibilityTests.HostWitness("V05"), "a", "c");
        Case("HP-15d", "a deconstruction helper copy with a changed unpacking pattern, original read first (V06)",
            DeconstructionMemoEligibilityTests.HostWitness("V06"), "a", "c");
        Case("HP-15e", "a deconstruction target body copied with a local shadowing source (V07)",
            DeconstructionMemoEligibilityTests.HostWitness("V07"), "a", "c");
        Case("HP-15f", "HP-15a with the changed target body constructed anew (H04-NEW)",
            DeconstructionMemoEligibilityTests.HostWitness("H04-NEW"), "a", "c");
        Case("HP-15g", "HP-15b with the changed target body constructed anew (H05-NEW)",
            DeconstructionMemoEligibilityTests.HostWitness("H05-NEW"), "a", "c");
        Case("HP-15h", "HP-15c with the changed helper and its caller constructed anew (V05-NEW)",
            DeconstructionMemoEligibilityTests.HostWitness("V05-NEW"), "a", "c");
        Case("HP-15i", "HP-15d with the changed helper and its caller constructed anew (V06-NEW)",
            DeconstructionMemoEligibilityTests.HostWitness("V06-NEW"), "a", "c");
        Case("HP-15j", "HP-15e with the local shadowing source constructed anew (V07-NEW)",
            DeconstructionMemoEligibilityTests.HostWitness("V07-NEW"), "a", "c");

        // HP-16: KL-06 — what a FAILED run leaves published. A failure keeps every entry a successful owner
        // published before it, and a failed owner publishes nothing; the generated guards compare both
        // sides' published entries on failing cases too. The root failure after a published X (the KL-06
        // witness), a failing owner chain under a host level, and a failed owner whose host dependency
        // stays published.
        Case("HP-16a", "a run that fails after X = 7 was published keeps the entry (rows X, 1 / 0)",
            Program([], [Prop("X", Body(N(7)))], R("X"), Div(N(1), N(0))), "X");
        Case("HP-16b", "a failing host property and the failing owner reading it publish nothing",
            OpenedThrough(Scope(null, Prop("P", Body(Div(N(1), N(0))))), [R("P")]), "P", "Run");
        Case("HP-16c", "a failed owner publishes nothing while its host dependency P stays published",
            OpenedThrough(Scope(null, Prop("P", Body(N(7)))), [R("P"), Div(N(1), N(0))]), "P", "Run");

        // HP-17: KL-07 — a host property holding a list of host-built strings, read through an opened block.
        // The neutral text writes strings between unescaped quotes, so the two-string list and the
        // one-string list (a host-built string holding the quote, which no source literal can) both read
        // L['a', 'b']; only their kl-struct-v1 identities tell them apart (NeutralCollisionPairs).
        Case("HP-17a", "KL-07: a host property holding the list of the two strings a and b",
            OpenedThrough(Scope(null, Prop("P", Body(ListOf(Str("a"), Str("b"))))), [R("P")]), "P");
        Case("HP-17b", "KL-07: a host property holding the list of the ONE host-built string a', 'b",
            OpenedThrough(Scope(null, Prop("P", Body(ListOf(Str("a', 'b"))))), [R("P")]), "P");

        // HP-18: MIS-EXPOSED host-built trees (EXPORTED-DETACHED, November 2026; replaced by owner decision 2026-12-12,
        // option B). An exported calculation inherits nothing from its reader — no need cell, no value, no binding
        // context — and a captured parameter read is lexical-only: it is read through its lexical owner's activation,
        // or it is unknownName. Each case hands both evaluators a tree whose `Exported` flag is FALSE — the property
        // reads an input of the call around it. Read inside its owner's call, it reads that call's input (until option B
        // both engines refused it, the detached evaluation's refusal); read where no activation binds the name, or
        // through a local-only member outside its owner, it is refused. The value is never shared across calls and never
        // read from whichever caller was live. The watched properties compare what each run published.
        {
            // (a)/(b) The former evaluation witness: a body reading a name it does not bind, exported,
            // on a host level and on the evaluator-owned block. Formerly S[1, 1], the first caller's x.
            static Property Unbound() => Prop("P", Body(X("x")));
            Case("HP-18a", "an exported host property reading a name it does not bind is refused, whoever reads it",
                OpenedThrough(Scope(null, Unbound()), [Call("G", N(1)), Call("G", N(2))], GReader()), "P");
            Case("HP-18b", "the same exported property declared by the evaluator-owned block is refused",
                OpenedThrough(Scope(null), [Call("G", N(1)), Call("G", N(2))], GReader(), Unbound()), "P");
            // (c) A host level that lists x among its Parameters is x's lexical owner, and no call
            // activates a host level: the local-only read finds no binding. Formerly S[1, 2], each
            // caller's own x.
            Case("HP-18c", "a local-only host property reading a parameter its unactivated host level names is refused",
                OpenedThrough(new ScopeCtx(null, L<Expr>(), L(Local("P", Body(X("x")), "x")), L("x")),
                    [Call("G", N(1)), Call("G", N(2))], GReader()), "P");

            // (d)–(i) F(y) declared by a host level, with ONE member falsely exported.
            static ScopeCtx Owner(Property[] members, params Expr[] rows) => Scope(null, Public("F", FnWith(["y"], members, rows)));
            static Property MisExposed(string name, params Expr[] rows) => Prop(name, Body(rows));
            Case("HP-18d", "a falsely exported P = y * 10 gives its call's 10 in ONE call (refused from November 2026 until 2026-12-12)",
                OpenedThrough(Owner([MisExposed("P", Mul(X("y"), N(10)))], R("P")), [Call("F", N(1))]), "P");
            Case("HP-18e", "the same P gives each call's own value in TWO calls, S[10, 20] (refused until 2026-12-12; S[10, 10], the first call's value twice, before November 2026)",
                OpenedThrough(Owner([MisExposed("P", Mul(X("y"), N(10)))], R("P")), [Call("F", N(1)), Call("F", N(2))]), "P");
            Case("HP-18f", "an explicit P() of the falsely exported P reads its own call's y in each call, S[20, 40] (refused until 2026-12-12; it published the first call's value before November 2026)",
                OpenedThrough(Owner([MisExposed("P", Mul(X("y"), N(10)))], Add(Call("P"), R("P"))), [Call("F", N(1)), Call("F", N(2))]), "P");
            // A falsely exported P navigating the correctly local-only Box.Q, in both row orders.
            static Property[] Navigating() =>
                [Prop("Box", Namespace(new Property("Q", Body(Mul(X("y"), N(10))), IsPublic: true, PropertyExposure.LocalOnlyCapturedAncestorParameters)
                    { RequiredAncestorParameters = L("y") })),
                 MisExposed("P", Add(Dot(R("Box"), "Q"), N(0)))];
            Case("HP-18g", "a falsely exported P navigating a local-only member: the owner's call publishes P and Q, then the outside read is refused at Q (until 2026-12-12 the call's own read was refused first; S[10, 10] before November 2026)",
                OpenedThrough(Owner(Navigating(), R("P")), [Call("F", N(1)), Dot(R("F"), "P")]), "P", "Q");
            Case("HP-18h", "the same navigation is refused when the outside read comes first",
                OpenedThrough(Owner(Navigating(), R("P")), [Dot(R("F"), "P"), Call("F", N(1))]), "P", "Q");
            // A falsely exported P reading the correctly local-only L, whose entry the row already
            // established: P reads its call's entry (until option B the refusal ran before the cache was consulted, so
            // the hit was refused too).
            Case("HP-18i", "a falsely exported P reading an ESTABLISHED local-only entry reads its call's entry, S[21, 41] (refused until 2026-12-12; S[21, 31] before November 2026)",
                OpenedThrough(Owner([Local("L", Body(Mul(X("y"), N(10))), "y"), MisExposed("P", Add(R("L"), N(1)))], Add(R("L"), R("P"))),
                    [Call("F", N(1)), Call("F", N(2))]), "L", "P");
            // The correctly classified twins.
            Case("HP-18j", "control: the same P declared local-only keeps one value per call",
                OpenedThrough(Owner([Local("P", Body(Mul(X("y"), N(10))), "y")], R("P")), [Call("F", N(1)), Call("F", N(2))]), "P");
            // Two ticks: every actual call of F has fresh bindings for the properties declared under it, so F(1) and
            // F(2) each evaluate T once.
            Ticking(2, "HP-18k", "control: a self-contained exported member of a called owner is evaluated once in each call of the owner",
                OpenedThrough(Owner([Prop("T", Body(Tick()))], Add(R("T"), X("y"))), [Call("F", N(1)), Call("F", N(2))]), "T");

            // (l)–(q) THE OTHER EXECUTED OPERATIONS on a parameter. The VALUE read is not the only operation
            // on a written parameter: where no activation supplies it (the static owners of HP-18p/q) it is refused
            // with unknownName where it is INVOKED (its CALLABLE projection — never the missing-callable report of a
            // usable value) and where it is TRANSPORTED as a supplied argument (while the supply is formed, although
            // the callee never demands it); inside its owner's call a falsely exported P invokes and transports the
            // call's parameter (HP-18l/n; refused until option B). Each mutant has its correctly classified control.
            static Property IncMember() => Public("Inc", Fn(["n"], Add(X("n"), N(1))));
            static Property IgnoreMember() => Public("Ignore", Fn(["z"], N(42)));
            static ScopeCtx OwnerBeside(Property helper, Property[] members, params Expr[] rows)
                => Scope(null, helper, Public("F", FnWith(["y"], members, rows)));
            static Expr Invoking() => Add(Call(X("y"), N(5)), N(0));
            static Expr Transporting() => Add(Call("Ignore", X("y")), N(0));
            Case("HP-18l", "a falsely exported P = y(5) + 0 invokes its call's parameter, 6 (refused where the parameter is INVOKED until 2026-12-12; notAnAlgorithm before November 2026)",
                OpenedThrough(OwnerBeside(IncMember(), [MisExposed("P", Invoking())], R("P")), [Call("F", R("Inc"))]), "P");
            Case("HP-18m", "control: the same P declared local-only invokes the supplied callable",
                OpenedThrough(OwnerBeside(IncMember(), [Local("P", Body(Invoking()), "y")], R("P")), [Call("F", R("Inc"))]), "P");
            Case("HP-18n", "a falsely exported P = Ignore(y) + 0 transports its call's parameter, 42 (refused where the parameter is TRANSPORTED until 2026-12-12)",
                OpenedThrough(OwnerBeside(IgnoreMember(), [MisExposed("P", Transporting())], R("P")), [Call("F", N(7))]), "P");
            Case("HP-18o", "control: the same P declared local-only transports the parameter and the callee ignores it",
                OpenedThrough(OwnerBeside(IgnoreMember(), [Local("P", Body(Transporting()), "y")], R("P")), [Call("F", N(7))]), "P");
            // A STATIC owner: G is never called, so inside the navigated member G.F the owner's `y` is
            // lexically owned and unavailable. No exported evaluation is involved, and H's own `y` —
            // the same name, dynamically live — never answers.
            static ScopeCtx StaticOwner(Property helper, Expr body) => Scope(null, helper,
                Public("G", FnWith(["y"], [Public("F", Fn(["n"], body))], N(0))),
                Public("H", Fn(["y"], Call(Dot(R("G"), "F"), N(1)))));
            Case("HP-18p", "a static owner's parameter is refused where a navigated member INVOKES it, never the caller's same-named callable (formerly 2)",
                OpenedThrough(StaticOwner(IncMember(), Call(X("y"), X("n"))), [Call("H", R("Inc"))]));
            Case("HP-18q", "a static owner's parameter is refused where a navigated member TRANSPORTS it (formerly 43)",
                OpenedThrough(StaticOwner(IgnoreMember(), Add(Call("Ignore", X("y")), X("n"))), [Call("H", N(7))]));

            // (r)–(u) The same through two more routes: the dot-only `string` intrinsic's receiver read, and a
            // SPREAD operand of a supply (refused until option B).
            static Expr StringReceiver() => Dot(X("y"), "string");
            static Expr SpreadOperand() => Add(Call("Inc", new Expr.SequenceSpread(X("y"))), N(0));
            Case("HP-18r", "a falsely exported P = y.string reads its call's parameter, '7' (refused at the intrinsic's receiver until 2026-12-12)",
                OpenedThrough(Owner([MisExposed("P", StringReceiver())], R("P")), [Call("F", N(7))]), "P");
            Case("HP-18s", "control: the same P declared local-only reads the receiver's text",
                OpenedThrough(Owner([Local("P", Body(StringReceiver()), "y")], R("P")), [Call("F", N(7))]), "P");
            Case("HP-18t", "a falsely exported P = Inc(y*) + 0 spreads its call's parameter, 8 (refused at the spread operand until 2026-12-12)",
                OpenedThrough(OwnerBeside(IncMember(), [MisExposed("P", SpreadOperand())], R("P")), [Call("F", N(7))]), "P");
            Case("HP-18u", "control: the same P declared local-only spreads the parameter",
                OpenedThrough(OwnerBeside(IncMember(), [Local("P", Body(SpreadOperand()), "y")], R("P")), [Call("F", N(7))]), "P");
        }

        // HP-19: RETAINED RUNTIME-ALIAS CELLS (ledger R-1, November 2026; R-1 retired by owner decision 2026-12-12,
        // option B). Until option B a retained binding cell recorded the input reads of its computation, and an exported
        // (detached) evaluation that reused a cell known to have read an input of an activation detached in it was refused
        // with the alias's own localOnlyProperty before the channel ran; a read the cell's computation made while such an
        // evaluation was served was refused where it happened. Since option B an exported calculation inherits nothing
        // from its reader and reads the cell inside its call's activation, so every witness gives the controls' values.
        // Parsed programs with members forced exported (the front end classifies them local-only); the controls keep
        // their values, and those that are the front end's own classification are judged.
        {
            const string Selector = "Cap(meta r) = r\nInc(n) = n + 1\nDbl(n) = n * 2\nSel(k) = if(k == 1, Cap(Inc(0)), Cap(Dbl(0)))\n";
            const string Witness = Selector + "F(y) = {\n  A = Sel(y).Algorithm\n  P = A(5) + 0\n  {0}\n}\nF(1), F(2)\n";
            // A comparable case whose tree is the front end's own classification of `source` and that is judged by Lean's
            // exposure judgment (`JudgesExposure`: the artifact also guards `exposureAgrees`, and its `eraseExposure`
            // control when the tree carries a local-only member). Every Classified program of HP-19 to HP-32 is judged:
            // HP-22 to HP-32 since December 2026, HP-19's and HP-20's eight correctly classified controls since 2026-12-08;
            // so are HP-35's three source controls and HP-39.
            void Judged(string id, string description, string source, params string[] watched)
                => cases.Add(new(id, description, Classified(source), L(watched)) { JudgesExposure = true });
            static string With(string template, string rows) => template.Replace("{0}", rows, StringComparison.Ordinal);
            Case("HP-19a", "a falsely exported sibling reusing the call's established alias cell reads it, S[S[6, 6], S[10, 10]] (refused with the alias's localOnlyProperty until 2026-12-12, R-1)",
                MisExposedSource(With(Witness, "A(5), P"), "F.P"), "P");
            Case("HP-19b", "the same sibling establishing the cell itself (the other row order), S[S[6, 6], S[10, 10]] (refused at the written y until 2026-12-12)",
                MisExposedSource(With(Witness, "P, A(5)"), "F.P"), "P");
            Case("HP-19c", "a falsely exported bare read of a parameter-rooted path alias after an attached read (the value route), S[S[2, 2], S[3, 3]] (refused until 2026-12-12, R-1)",
                MisExposedSource("G(v) = v + 1\nF(y) = {\n  A = y.G\n  P = A + 0\n  A + 0, P\n}\nF(1), F(2)\n", "F.P"), "P");
            Case("HP-19d", "a local-only HIT inside the cell's computation, then the sibling's reuse, S[S[6, 6, 6], S[10, 10, 10]] (refused until 2026-12-12, R-1)",
                MisExposedSource(Selector + "F(y) = {\n  L = Sel(y)\n  A = L.Algorithm\n  P = A(5) + 0\n  L.Algorithm(5), A(5), P\n}\nF(1), F(2)\n", "F.P"), "P");
            Case("HP-19e", "a cell whose computation reuses another retained cell, then the sibling's reuse, S[S[6, 6, 6], S[10, 10, 10]] (refused until 2026-12-12, R-1)",
                MisExposedSource(Selector + "F(y) = {\n  B = Sel(y).Algorithm\n  A = Cap(B(0)).Algorithm\n  P = A(5) + 0\n  B(5), A(5), P\n}\nF(1), F(2)\n", "F.P"), "P");
            Case("HP-19f", "R-1 control: an INDEPENDENT local-only alias cell is shared with the falsely exported sibling",
                MisExposedSource("Cap(meta r) = r\nInc(n) = n + 1\nDbl(n) = n * 2\nF(y) = {\n  A = if(true, Cap(Inc(0)), Cap(Dbl(y))).Algorithm\n  P = A(5) + 0\n  A(5), P\n}\nF(1), F(2)\n", "F.P"), "P");
            Judged("HP-19g", "R-1 control: the witness correctly classified keeps S[S[6, 6], S[10, 10]]",
                With(Witness, "A(5), P"), "P");

            // DEFERRED READS: the cell's VALUE is a lazy list built in its own computation, whose positions read
            // y only when read. THE DEMAND DECIDED (owner decision 2026-11-24): the read was refused while a detached
            // evaluation that detached y's activation was served, and was the row's own otherwise; since option B every
            // such read is the call's own.
            const string Lazy = "Cap(meta r) = r\nF(y) = {\n  Mk(v) = {\n    Z(*xs) = [1, 2].map{ n + y }\n    Cap(Z())\n  }\n  A = Mk(5).Algorithm\n  P = {0}\n  Q = P[0] + 0\n  {1}\n}\nF(1), F(2)\n";
            static string Rows(string template, string p, string rows)
                => template.Replace("{0}", p, StringComparison.Ordinal).Replace("{1}", rows, StringComparison.Ordinal);
            Case("HP-19h", "a falsely exported sibling reading a lazy position of a reused cell, S[S[2, 2], S[2, 3]] (refused at the deferred read until 2026-12-12, R-1)",
                MisExposedSource(Rows(Lazy, "A[0] + 0", "A.count, P"), "F.P"), "P");
            Case("HP-19i", "the same sibling establishing the cell itself (the other row order), S[S[2, 2], S[3, 2]] (refused at the deferred read until 2026-12-12)",
                MisExposedSource(Rows(Lazy, "A[0] + 0", "P, A.count"), "F.P"), "P");
            Case("HP-19j", "R-1 (owner decision): after the sibling read only the count, the attached row's later read of a position uses the row's own input",
                MisExposedSource(Rows(Lazy, "A.count + 0", "A.count, P, A[1]"), "F.P"), "P");
            Case("HP-19k", "R-1: a lazy value carried out of the sibling unread and read by the ROW is the row's own read",
                MisExposedSource(Rows(Lazy, "A.take(2)", "A.count, P[0]"), "F.P"), "P");
            Case("HP-19l", "a cell whose VALUE is another cell's lazy value, S[S[2, 2, 2], S[2, 2, 3]] (refused at the deferred read until 2026-12-12, R-1)",
                MisExposedSource("Cap(meta r) = r\nF(y) = {\n  Mk(v) = {\n    Z(*xs) = [1, 2].map{ n + y }\n    Cap(Z())\n  }\n  B = Mk(5).Algorithm\n  Mk2(v) = {\n    W(*xs) = B\n    Cap(W())\n  }\n  A = Mk2(0).Algorithm\n  P = A[0] + 0\n  B.count, A.count, P\n}\nF(1), F(2)\n", "F.P"), "P");
            Case("HP-19m", "R-1 control: an INDEPENDENT lazy value is shared with the falsely exported sibling",
                MisExposedSource("Cap(meta r) = r\nDbl(n) = n * 2\nZ0(*xs) = [1, 2].map{ n + 1 }\nF(y) = {\n  A = if(true, Cap(Z0()), Cap(Dbl(y))).Algorithm\n  P = A[0] + 0\n  A.count, P\n}\nF(1), F(2)\n", "F.P"), "P");
            Judged("HP-19n", "R-1 control: the lazy witness correctly classified keeps S[S[2, 2], S[2, 3]]",
                Rows(Lazy, "A[0] + 0", "A.count, P"), "P");
            Case("HP-19o", "R-1 (owner decision): the count-only sibling FIRST establishes the cell at the call's own watermark, and the row's later position read uses the row's own input",
                MisExposedSource(Rows(Lazy, "A.count + 0", "P, A.count, A[1]"), "F.P"), "P");
            Case("HP-19p", "a warm cell: the sibling demands a position the row already read, S[S[2, 3, 3], S[2, 4, 4]] (its reuse was refused until 2026-12-12, R-1)",
                MisExposedSource(Rows(Lazy, "A[1] + 0", "A.count, A[1], P"), "F.P"), "P");
            Case("HP-19q", "a second falsely exported sibling demanding the escaped position, S[S[2, 2], S[2, 3]] (refused at the deferred read until 2026-12-12, R-1)",
                MisExposedSource(Rows(Lazy, "A.take(2)", "A.count, Q"), "F.P", "F.Q"), "P", "Q");

            // A CORRECTLY CLASSIFIED program (review 050804fe, finding 1): the activation supplying z is recorded
            // inside B's own computation, so forwarding B's list through A keeps that input B's own.
            const string Forwarded = "Cap(meta r) = r\nBuild(z) = {\n  Z(*xs) = [1, 2].map{ n + z }\n  Cap(Z())\n}\nB = Build(5).Algorithm\nBuild2(v) = {\n  W(*xs) = B\n  Cap(W())\n}\nA = Build2(0).Algorithm\nObserve = A.count + 0\n{0}\n";
            Judged("HP-19r", "R-1 control (correctly classified): a list forwarded through a second root alias keeps its freshly owned input",
                With(Forwarded, "B.count, A.count, Observe, A[0]"), "Observe");
            Judged("HP-19s", "R-1 control (correctly classified): the same with the count reads in the other order",
                With(Forwarded, "A.count, B.count, Observe, A[0]"), "Observe");
            Judged("HP-19t", "R-1 control (correctly classified): the same with the exported reader establishing the second alias",
                With(Forwarded, "B.count, Observe, A[0]"), "Observe");

            // AN ADMITTED LOCAL-ONLY MEMBER ACCESS is an input read (finding 2): the member's accessibility uses
            // the enclosing activation although the selected branch never reads y.
            const string Member = "Cap(meta r) = r\nF(y) = {\n  Box = {\n    public G(x) = if(true, x + 1, y + 0)\n  }\n  A = Cap(Box.G(0)).Algorithm\n  P = A(5) + 0\n  {0}\n}\nF(1)\n";
            const string MemberCall = "Cap(meta r) = r\nInc(x) = x + 1\nF(y) = {\n  Box = { public Mk(k) = if(true, Cap(Inc(0)), y + 0) }\n  A = Box.Mk(0).Algorithm\n  P = A(5) + 0\n  {0}\n}\nF(1)\n";
            Case("HP-19u", "an admitted access of a local-only member in the cell's computation, then the sibling's reuse, S[6, 6] (refused until 2026-12-12, R-1)",
                MisExposedSource(With(Member, "A(5), P"), "F.P"), "P");
            Case("HP-19v", "the same sibling establishing the cell (the other row order), S[6, 6] (refused at the member access until 2026-12-12)",
                MisExposedSource(With(Member, "P, A(5)"), "F.P"), "P");
            Judged("HP-19w", "R-1 control: the member witness correctly classified keeps S[6, 6]",
                With(Member, "A(5), P"), "P");
            Case("HP-19x", "the same through a CALL of the local-only member as the cell's receiver, S[6, 6] (refused until 2026-12-12, R-1)",
                MisExposedSource(With(MemberCall, "A(5), P"), "F.P"), "P");
            Case("HP-19y", "the member call with the sibling first, S[6, 6] (refused at the member access until 2026-12-12)",
                MisExposedSource(With(MemberCall, "P, A(5)"), "F.P"), "P");

            // A KNOWN DEPENDENT CELL'S COLD VALUE CHANNEL (finding 3): Same(A, A) warms the CALLABLE, which reads y; the
            // sibling's VALUE request ran nothing until 2026-12-12, refused before the channel's effect. Since exported
            // calculations inherit nothing from their reader (owner decision 2026-12-12, option B) the falsely exported P
            // reads A inside F(1)'s activation and runs the channel.
            // One tick: tick() is executed only by Effect's body, which only an execution of the plan Cap(Effect()) runs.
            // Warming the callable projects Effect without running it, and Same(f, f) = 0 never invokes f. The exported P's
            // request for A's VALUE is the only execution the program asks for, and it runs once (evaluator-and-hosting.md
            // § The `tick()` diagnostic counter: obtaining or transporting the callable executes nothing).
            Ticking(1, "HP-19z", "a cold VALUE channel of a cell known to depend on y runs once for the falsely exported P (refused before it ran until 2026-12-12)",
                MisExposedSource("Cap(meta r) = r\nEffect(*xs) = tick()\nSel(k) = if(k == 1, Cap(Effect()), Cap(Effect()))\nSame(f, f) = 0\nF(y) = {\n  A = Sel(y).Algorithm\n  P = A + 0\n  Same(A, A), P\n}\nF(1)\n", "F.P"), "P");

            // THE `open` ROUTE (November 26 2026): an `open`-provided local-only member's admission is judged by the
            // lexical lookup, a state-free judgment of the model, and recorded where the selected member is consumed
            // (`noteOpenAccess` in `lookupLexicalPropertyNoted`), so the reuse was refused in both row orders until option
            // B, which gives the control's value.
            const string Opened = "Cap(meta r) = r\nF(y) = {\n  open Box\n  Box = {\n    public G(x) = if(true, x + 1, y + 0)\n  }\n  A = Cap(G(0)).Algorithm\n  P = A(5) + 0\n  {0}\n}\nF(1)\n";
            // HP-20f's cell selects Sel through the open as the CALLEE of its link's receiver call `Sel(1)` (HP-24e is the
            // same program correctly classified).
            const string OpenedReceiver = "Cap(meta r) = r\nEffect(*xs) = tick()\nSame(f, f) = 0\nF(y) = {\n  open Box\n  Box = {\n    public Sel(k) = if(true, Cap(Effect()), y + 0)\n  }\n  A = Sel(1).Algorithm\n  P = A + 0\n  Same(A, A), P\n}\nF(1)\n";
            Case("HP-20a", "open route: an open-provided local-only member's admitted access, then the sibling's reuse, S[6, 6] (refused until 2026-12-12, R-1; unrefused before November 26 2026)",
                MisExposedSource(With(Opened, "A(5), P"), "F.P"), "P");
            Case("HP-20b", "open route: the same sibling establishing the cell (the other row order), S[6, 6] (refused at the member access until 2026-12-12)",
                MisExposedSource(With(Opened, "P, A(5)"), "F.P"), "P");
            Judged("HP-20c", "R-1 control: the open witness correctly classified keeps S[6, 6]",
                With(Opened, "P, A(5)"), "P");
            const string OpenedForwarded = "Cap(meta r) = r\nF(y) = {\n  open Box\n  Box = {\n    public G(x) = if(true, x + 1, y + 0)\n  }\n  B = Cap(G(0)).Algorithm\n  A = Cap(B(0)).Algorithm\n  P = A(5) + 0\n  {0}\n}\nF(1)\n";
            Case("HP-20d", "open route: the forwarded access of a cell whose reuse the row's cell makes, then the sibling's reuse, S[6, 6, 6] (refused until 2026-12-12, R-1)",
                MisExposedSource(With(OpenedForwarded, "B(5), A(5), P"), "F.P"), "P");
            Case("HP-20e", "open route: the forwarded shape with the sibling first, S[6, 6, 6] (refused at the member access until 2026-12-12)",
                MisExposedSource(With(OpenedForwarded, "P, B(5), A(5)"), "F.P"), "P");
            // One tick, as HP-19z: only the falsely exported P's request for A's VALUE executes the plan Cap(Effect()), once.
            cases.Add(new("HP-20f", "open route: a cold VALUE channel of a cell known to depend on an open access runs once for the falsely exported P (refused before its effect ran until 2026-12-12)",
                MisExposedSource(OpenedReceiver, "F.P"), L("P")) { ExpectedTickCount = 1 });
            Judged("HP-20g", "R-1 control: an EXPORTED member of a local-only provider is no input; the exported sibling shares the cell",
                "Cap(meta r) = r\nF(y) = {\n  open Box\n  Box = {\n    public G(x) = x + 1\n    public H = y + 0\n  }\n  A = Cap(G(0)).Algorithm\n  P = A(5) + 0\n  P, A(5)\n}\nF(1)\n", "P");

            // THE OPEN-TARGET RULE (owner decision November 2026, Option C; formerly the open-target qualification):
            // the member steps of an `open` TARGET's path are judged when the level's opens are resolved, returned with
            // the resolution and noted where a selection through the level is consumed (`noteOpenAdmission` from
            // `noteOpenAccess`), so a reuse whose cell selected through a local-only target step was refused in both
            // row orders until option B, which gives the control's value.
            const string OpenedTarget = "Cap(meta r) = r\nF(y) = {\n  open Box.Sub\n  Box = {\n    public Sub = {\n      public G(x) = x + 1\n      y\n    }\n    0\n  }\n  A = Cap(G(0)).Algorithm\n  P = A(5) + 0\n  {0}\n}\nF(1)\n";
            Case("HP-20h", "open-target rule: a local-only open target's path step in the cell's computation, attached read first, then the sibling's reuse, S[6, 6] (refused until 2026-12-12, R-1; unrefused before November 2026)",
                MisExposedSource(With(OpenedTarget, "A(5), P"), "F.P"), "P");
            Case("HP-20i", "open-target rule: the sibling first, S[6, 6] (refused at the target's step Sub until 2026-12-12; unrefused before November 2026)",
                MisExposedSource(With(OpenedTarget, "P, A(5)"), "F.P"), "P");

            // THE OPEN-TARGET RULE'S WITNESSES (HP-22; owner decision November 2026, Option C of
            // docs/design/r1-open-target-owner-decision-brief-2026-11.md). Until option B both engines refused every
            // falsely exported reuse — the warm reuse with the alias's refusal, the cold establishment at the target's
            // step, as the sibling's own direct use; since option B each reads inside F(1) and gives the controls'
            // value. The failures, the ambiguity and the controls keep their outcomes, and the sibling's own direct use on
            // the ambiguous host tree is the ambiguity (HP-22o).
            const string TargetFamily = "Cap(meta r) = r\nF(y) = {\n  open TARGETS\n  Box = {\n    public Sub = {\n      public SUB(x) = x + 1\n      y\n    }\n    0\n  }\n  Other = { public OTHER(x) = x + 1 }\n  DECLS\n  A = Cap(G(0)).Algorithm\n  P = BODY + 0\n  ROWS\n}\nF(1)\n";
            static string Target(string targets, string sub, string other, string decls, string body, string rows)
                => TargetFamily.Replace("TARGETS", targets, StringComparison.Ordinal).Replace("SUB", sub, StringComparison.Ordinal)
                    .Replace("OTHER", other, StringComparison.Ordinal).Replace("DECLS", decls, StringComparison.Ordinal)
                    .Replace("BODY", body, StringComparison.Ordinal).Replace("ROWS", rows, StringComparison.Ordinal);
            Case("HP-22a", "open-target rule: the sibling's own direct use through open Box.Sub, 6 (refused at the step Sub until 2026-12-12)",
                MisExposedSource(Target("Box.Sub", "G", "K", "", "G(5)", "P"), "F.P"), "P");
            Case("HP-22b", "open-target rule: open L with L = Box.Sub, attached read first, then the sibling's reuse, S[6, 6] (refused until 2026-12-12; unrefused before November 2026)",
                MisExposedSource(Target("L", "G", "K", "L = Box.Sub", "A(5)", "A(5), P"), "F.P"), "P");
            Case("HP-22c", "open-target rule: open L with L = Box.Sub, the sibling first, S[6, 6] (refused at the reference's step Sub until 2026-12-12; unrefused before November 2026)",
                MisExposedSource(Target("L", "G", "K", "L = Box.Sub", "A(5)", "P, A(5)"), "F.P"), "P");
            Case("HP-22d", "open-target rule: the sibling's own direct use through open L, 6 (refused at the reference's step Sub until 2026-12-12)",
                MisExposedSource(Target("L", "G", "K", "L = Box.Sub", "G(5)", "P"), "F.P"), "P");
            Case("HP-22e", "open-target rule: the row reads through the level first (memoized in C#), attached read of the cell next, then the sibling's reuse, S[2, 6, 6] (refused until 2026-12-12)",
                MisExposedSource(Target("Box.Sub", "G", "K", "", "A(5)", "G(1), A(5), P"), "F.P"), "P");
            Case("HP-22f", "open-target rule: the row reads through the level first, the sibling establishes the cell, S[2, 6, 6] (refused at the step until 2026-12-12)",
                MisExposedSource(Target("Box.Sub", "G", "K", "", "A(5)", "G(1), P, A(5)"), "F.P"), "P");
            Case("HP-22g", "open-target rule: G from the self-contained Other beside a local-only sibling target, attached read first, then the sibling's reuse, S[6, 6] (refused until 2026-12-12)",
                MisExposedSource(Target("Box.Sub, Other", "H", "G", "", "A(5)", "A(5), P"), "F.P"), "P");
            Case("HP-22h", "open-target rule: the unrelated local-only sibling target, the sibling first, S[6, 6] (refused at the unrelated target's step until 2026-12-12)",
                MisExposedSource(Target("Box.Sub, Other", "H", "G", "", "A(5)", "P, A(5)"), "F.P"), "P");
            Case("HP-22i", "open-target rule: the sibling's own direct use beside the unrelated local-only target, 6 (refused at that target's step until 2026-12-12)",
                MisExposedSource(Target("Box.Sub, Other", "H", "G", "", "G(5)", "P"), "F.P"), "P");
            const string EnclosingLevel = "open Other\nCap(meta r) = r\nOther = { public G(x) = x + 1 }\nF(y) = {\n  open Box.Sub\n  Box = {\n    public Sub = {\n      public H(x) = x\n      y\n    }\n    0\n  }\n  A = Cap(G(0)).Algorithm\n  P = BODY + 0\n  ROWS\n}\nF(1)\n";
            static string Enclosing(string body, string rows)
                => EnclosingLevel.Replace("BODY", body, StringComparison.Ordinal).Replace("ROWS", rows, StringComparison.Ordinal);
            Case("HP-22j", "open-target rule: a consulted level that does not decide the name (the root's open Other does), the sibling first, S[6, 6] (refused at that level's step until 2026-12-12)",
                MisExposedSource(Enclosing("A(5)", "P, A(5)"), "F.P"), "P");
            Case("HP-22k", "open-target rule: the sibling's own direct use through the consulted level, 6 (refused at that level's step until 2026-12-12)",
                MisExposedSource(Enclosing("G(5)", "P"), "F.P"), "P");
            // The source holds the open target step `Lib.Inner`, written on F outside Lib: a read that can never pass, refused
            // before the program runs since the owner decision of 2026-12-09 (Option B). Until then this was a judged source
            // control; its tree is now a host tree, which keeps the run-time rule this case pins.
            Case("HP-22l", "R-1 open-target rule: a sibling target that can never pass fails every lookup of its level (genuinely exported P; a host tree of source the front end refuses)",
                RefusedSource("Cap(meta r) = r\nF(y) = {\n  open Other, Lib.Inner\n  Lib(p) = {\n    public Inner = {\n      public Z = 1\n      p\n    }\n    p\n  }\n  Other = { public G(x) = x + 1 }\n  A = Cap(G(0)).Algorithm\n  P = A(5) + 0\n  P, A(5)\n}\nF(1)\n"), "P");
            Judged("HP-22m", "R-1 open-target rule control: F's own G shadows the open-provided one, no open is consulted; the genuinely exported sibling shares",
                Target("Box.Sub", "G", "K", "G(x) = x + 1", "A(5)", "P, A(5)"), "P");
            Case("HP-22n", "R-1 open-target rule: two providers offer G (host tree), the sibling first — the lookup's ambiguousOpen",
                RenamedSource(MisExposedSource(Target("Box.Sub, Other", "G", "K", "", "A(5)", "P, A(5)"), "F.P"), "F.Other.K", "G"), "P");
            Case("HP-22o", "open-target rule: the falsely exported sibling's own direct use on the ambiguous host tree is the lookup's ambiguousOpen, as in HP-22n (refused at Sub first until 2026-12-12)",
                RenamedSource(MisExposedSource(Target("Box.Sub, Other", "G", "K", "", "G(5)", "P"), "F.P"), "F.Other.K", "G"), "P");
            Judged("HP-22p", "R-1 open-target rule control: an exported target step is admitted through no activation; the genuinely exported sibling shares",
                "Cap(meta r) = r\nF(y) = {\n  open Box.Sub\n  Box = {\n    public Sub = { public G(x) = x + 1 }\n    public H = y + 0\n  }\n  A = Cap(G(0)).Algorithm\n  P = A(5) + 0\n  P, A(5)\n}\nF(1)\n", "P");
            Judged("HP-22q", "R-1 open-target rule control: the same exported step through L = Box.Sub",
                "Cap(meta r) = r\nF(y) = {\n  open L\n  Box = {\n    public Sub = { public G(x) = x + 1 }\n    public H = y + 0\n  }\n  L = Box.Sub\n  A = Cap(G(0)).Algorithm\n  P = A(5) + 0\n  P, A(5)\n}\nF(1)\n", "P");
            Judged("HP-22r", "R-1 open-target rule control: a nearer level decides the name, F's local-only target is never consulted; the genuinely exported sibling shares",
                "Cap(meta r) = r\nF(y) = {\n  open Box.Sub\n  Box = {\n    public Sub = {\n      public G(x) = x + 1\n      y\n    }\n    0\n  }\n  Other = { public G(x) = x + 1 }\n  Mk(k) = {\n    open Other\n    Cap(G(k))\n  }\n  A = Mk(0).Algorithm\n  P = A(5) + 0\n  P, A(5)\n}\nF(1)\n", "P");
            Judged("HP-22s", "R-1 open-target rule control: correctly classified, the local-only sibling reads the cell through open L attached",
                Target("L", "G", "K", "L = Box.Sub", "A(5)", "P, A(5)"), "P");

            // THE ADMISSION EVIDENCE ITSELF (the openConsumptions guards, OpenConsumptionTrace): correctly classified shapes
            // whose consumed selection carries several admissions in a fixed order — shared reference paths (C# keeps one
            // remembered range per later target and replays it), a nested shared prefix, two consulted levels that do not
            // decide (owners in the opposite order of their steps), two written targets of one provider, a remembered member
            // end, a repeated written key — and the shared paths when the falsely exported sibling establishes the cell (refused
            // at their first step until option B). HP-22y selects two different members per activation, each time in B, A order.
            static string Shared(string targets, string sub, string other, string decls, string body, string rows, string member)
                => Target(targets, sub, other, decls, body, rows).Replace($"public {sub}(x) = x + 1", member, StringComparison.Ordinal);
            const string Bin = "public Bin = {\n        public G(x) = x + 1\n        y\n      }";
            const string BinNext = "public Bin = {\n        public Next = { y }\n        y\n      }";
            const string SharedDecls = "L = Box.Sub.Bin\n  M = L\n  N = L";
            Judged("HP-22t", "R-1 admission evidence: open L, M, N over one reference path Box.Sub.Bin — six steps, each later target's walk replayed under its own frame",
                Shared("L, M, N", "G", "K", SharedDecls, "A(5)", "A(5), P", Bin), "P");
            Judged("HP-22u", "R-1 admission evidence: a nested shared prefix (M = L.Next, N = M) beside the self-contained provider Other — eight steps",
                Shared("L, M, N, Other", "H", "G", "L = Box.Sub.Bin\n  M = L.Next\n  N = M", "A(5)", "A(5), P", BinNext), "P");
            var threeLevels = SourceProvenance.ParseValid("""
                open Other
                Other = { public G(x) = x + 1 }
                Cap(meta r) = r
                Outer(y) = {
                  open Box.Sub
                  Box = { public Sub = { y } }
                  Inner(z) = {
                    open Lib.Sub
                    Lib = { public Sub = { z } }
                    A = Cap(G(0)).Algorithm
                    P = A(5) + 0
                    A(5), P
                  }
                  Inner(2)
                }
                Outer(1)
                """).Root;
            // A host-owned open level resolves on every lookup. The consuming projection must combine its fresh
            // deciding selection with the admissions of the two memoized, non-deciding inner levels.
            var host = ScopeOpening(null, [R("Other")], threeLevels.Properties.Single(p => p.Name == "Other"));
            Case("HP-22v", "R-1 admission evidence: Inner's Lib.Sub (owner z) before Outer's Box.Sub (owner y); the consuming lookup resolves the host's open Other",
                OpenedThrough(host, [Call("Outer", N(1))], [.. threeLevels.Properties.Where(p => p.Name != "Other")]), "P");
            Judged("HP-22w", "R-1 admission evidence: open Box.Sub, L with L = Box.Sub — one provider, the admissions of both walks",
                Target("Box.Sub, L", "G", "K", "L = Box.Sub", "A(5)", "A(5), P"), "P");
            Judged("HP-22x", "R-1 admission evidence: open L, M with M = L — the second walk jumps to the first's remembered end and replays its step",
                Target("L, M", "G", "K", "L = Box.Sub\n  M = L", "A(5)", "A(5), P"), "P");
            Judged("HP-22y", "R-1 admission evidence: a repeated written key walks once per lookup; B then A select different providers in each of two activations",
                Target("Box.Sub, Box.Sub, Other", "G", "K", "B = Cap(K(0)).Algorithm", "A(5)", "B(5), A(5), P")
                    .Replace("F(1)\n", "F(1), F(2)\n", StringComparison.Ordinal), "P");
            Case("HP-22z", "admission evidence: the shared paths of HP-22t with a falsely exported P first, the same six-step evidence with every step noted, S[6, 6] (refused at its first step until 2026-12-12)",
                MisExposedSource(Shared("L, M, N", "G", "K", SharedDecls, "A(5)", "P, A(5)", Bin), "F.P"), "P");

            // One tick: the falsely exported P's calculation reads A inside F(1)'s activation; A's one computation evaluates
            // Sel(1), whose condition executes tick() once. P publishes [6] and the row reads its element.
            cases.Add(new("HP-21a", "the escaped element projects its alias inside F(1)'s activation and ticks once (refused y before tick until 2026-12-12)",
                MisExposedSource(EscapedAliasCall, "F.P"), L("P")) { ExpectedTickCount = 1 });

            // HP-23: RETURNED CALLABLES ACROSS EXPORTED READS (November 2026). The activation behind a callable a retained cell
            // or another exported calculation returned keeps supplying that callable's own inputs, whichever row came first.
            // Until owner decision 2026-12-12 (option B) a detached evaluation detached the activations of the levels
            // enclosing its binding, so an input of an enclosing call was refused (HP-23i…k); since option B an exported
            // calculation inherits nothing from its reader and those inputs are read through their calls too. Positive cases
            // are classified by the front end itself.
            const string Returned = "Cap(meta r) = r\nBuild(z) = {\n  G(x) = x + z\n  Cap(G(0))\n}\nB = Build(5).Algorithm\nObserve = B(1) + 0\n";
            const string ReturnedInner = "Cap(meta r) = r\nF(y) = {\n  Build(z) = {\n    G(x) = x + z\n    Cap(G(0))\n  }\n  B = Build(5).Algorithm\n  Observe = B(1) + 0\n  {0}\n}\n";
            const string ReturnedReadingY = "Cap(meta r) = r\nF(y) = {\n  Build(z) = {\n    G(x) = x + z + y\n    Cap(G(0))\n  }\n  B = Build(5).Algorithm\n  Observe = B(1) + 0\n  {0}\n}\nF(1)\n";
            Judged("HP-23a", "returned callable: the row establishes B first, the detached Observe reads Build's z through it (formerly unknownName z)",
                Returned + "B(2), Observe\n", "Observe");
            Judged("HP-23b", "returned callable: the detached Observe first (S[6, 7] before and after)",
                Returned + "Observe, B(2)\n", "Observe");
            Judged("HP-23c", "returned callable inside a call of F, the row first: F's activation encloses Observe, Build's does not",
                With(ReturnedInner, "B(2), Observe, y") + "F(1)\n", "Observe");
            Judged("HP-23d", "returned callable inside fresh calls F(1), F(2), the sibling first",
                With(ReturnedInner, "Observe, B(2), y") + "F(1), F(2)\n", "Observe");
            Judged("HP-23e", "the callable of a call-reference value, C.Algorithm(2) first",
                "Cap(meta r) = r\nBuild(z) = {\n  G(x) = x + z\n  Cap(G(0))\n}\nC = Build(5)\nObserve = C.Algorithm(1) + 0\nC.Algorithm(2), Observe\n", "Observe");
            Judged("HP-23f", "a local-only member of the callable's level, keyed on Build's activation, read by the callable for the detached Observe",
                "Cap(meta r) = r\nBuild(z) = {\n  L = z + 1\n  G(x) = x + L\n  Cap(G(0))\n}\nB = Build(5).Algorithm\nObserve = B(1) + 0\nB(2), Observe\n", "Observe");
            Judged("HP-23g", "R-1: a local-only alias of the callable's level read Mk's y; the reuse judgment admits the detached Observe (dependsFor)",
                Selector + "Mk(y) = {\n  C = Sel(y).Algorithm\n  G(x) = C(x) + 0\n  Cap(G(0))\n}\nB = Mk(1).Algorithm\nObserve = B(5) + 0\nB(5), Observe\n", "Observe");
            Judged("HP-23h", "R-1: a retained cell's row invokes another cell's returned callable; the detached Observe reuses it",
                "Cap(meta r) = r\nBuild(z) = {\n  G(x) = x + z\n  Cap(G(0))\n}\nB2 = Build(5).Algorithm\nRe(w) = {\n  u = B2(w)\n  H(x) = x + w\n  if(u > 0, Cap(H(0)), Cap(H(1)))\n}\nB = Re(1).Algorithm\nObserve = B(1) + 0\nB2(1), B(2), Observe\n", "Observe");
            Case("HP-23i", "the callable reads F's y too: the forced exported Observe reads y through F(1), the row first, S[8, 7] (refused at y until 2026-12-12)",
                MisExposedSource(With(ReturnedReadingY, "B(2), Observe"), "F.B", "F.Observe"), "Observe");
            Case("HP-23j", "the callable reads F's y too: forced exported, the sibling first, S[7, 8] (refused at y until 2026-12-12)",
                MisExposedSource(With(ReturnedReadingY, "Observe, B(2)"), "F.B", "F.Observe"), "Observe");
            Case("HP-23k", "a falsely exported Q declared in the callable's level, read through the callable, reads its activation's z, S[8, 7] (refused at z until 2026-12-12)",
                MisExposedSource("Cap(meta r) = r\nBuild(z) = {\n  Q = z + 1\n  G(x) = x + Q\n  Cap(G(0))\n}\nB = Build(5).Algorithm\nObserve = B(1) + 0\nB(2), Observe\n", "Build.Q"), "Observe");
            Judged("HP-23l", "a deferred position of the returned callable's cell reads its own captured y while Observe is served",
                "Cap(meta r) = r\nMk(y) = {\n  Z(*xs) = [1, 2].map{ n + y }\n  C = Cap(Z()).Algorithm\n  G(i) = C[i] + 0\n  Cap(G(0))\n}\nB = Mk(1).Algorithm\nObserve = B(1) + 0\nB(0), Observe\n", "Observe");
            Judged("HP-23n", "R-1: the reader's own enclosing call is recorded after the cell's read of Mk's y; the record keeps every read and the reader detaches none",
                Selector + "Mk(y) = {\n  C = Sel(y).Algorithm\n  G(x) = C(x) + 0\n  Cap(G(0))\n}\nB = Mk(1).Algorithm\nK(v) = {\n  Observe = B(5) + 0\n  Observe, v\n}\nB(5), K(3)\n", "Observe");
            cases.Add(new("HP-23m", "per-call isolation: each call of F has its own activation of Build and its own exported T, shared by the row and Observe",
                Classified(With(ReturnedInner, "B(2), Observe, y").Replace("    G(x) = x + z", "    T = tick()\n    G(x) = x + z + T", StringComparison.Ordinal) + "F(1), F(2)\n"),
                L("Observe", "T")) { ExpectedTickCount = 2, JudgesExposure = true });

            // HP-24: THE ADMISSION EVIDENCE AT A SUPPLIED LINK RECEIVER'S CALLEE (ledger R-1; the openReceiverConsumptions
            // guards, OpenConsumptionTrace). `A = Mk(0).Algorithm` supplies the receiver call `Mk(0)`, whose VALUE selects Mk
            // through the open: from a cold and a memoized level, when the falsely exported sibling establishes the cell (refused
            // at the target's step until option B), and HP-20f's program correctly classified. HP-24d's two receivers start in the
            // reverse of their links' written order, each with its own consulted levels; HP-24f's plain supplied calls are
            // demanded in the reverse of their allocation order, which Lean's breakpoint replays observe (the plain-call site,
            // openPlainCallConsumptions).
            const string Receiver = "Cap(meta r) = r\nF(y) = {\n  open Box.Sub\n  Box = {\n    public Sub = {\n      public Mk(k) = Cap(Inc(k))\n      public H(k) = k\n      y\n    }\n    0\n  }\n  Inc(x) = x + 1\n  A = Mk(0).Algorithm\n  P = A(5) + 0\n  {0}\n}\nF(1)\n";
            Judged("HP-24a", "R-1 receiver callee: the receiver Mk(0)'s VALUE selects Mk through open Box.Sub, cold, with the step Sub",
                With(Receiver, "A(5), P"), "P");
            Judged("HP-24b", "R-1 receiver callee: the row's H(1) resolves the level first (memoized in C#), the receiver reuses it",
                With(Receiver, "H(1), A(5), P"), "P");
            Case("HP-24c", "receiver callee: the falsely exported sibling establishes the cell, S[6, 6] (refused at the receiver's step Sub until 2026-12-12)",
                MisExposedSource(With(Receiver, "P, A(5)"), "F.P"), "P");
            const string Receivers = "Cap(meta r) = r\nF(y) = {\n  open Box.Sub\n  Box = {\n    public Sub = {\n      public Mk(k) = Cap(Inc(k))\n      y\n    }\n    0\n  }\n  Inc(x) = x + 1\n  Dec(x) = x - 1\n  Both(f, g) = if(g(0) + f(0) > 0, Cap(Inc(0)), Cap(Dec(0)))\n  Sel(k) = {\n    open Lib.Inner\n    Lib = {\n      public Inner = {\n        public Mk2(j) = Cap(Dec(j))\n        k\n      }\n      0\n    }\n    Both(Mk(k).Algorithm, Mk2(k).Algorithm)\n  }\n  A = Sel(0).Algorithm\n  P = A(5) + 0\n  A(5), P\n}\nF(1)\n";
            Judged("HP-24d", "R-1 receiver callees: Both(f, g) invokes g first, so Mk2's receiver (decided at Sel's level) starts before Mk's (Sel's level, then F's)",
                Receivers, "P");
            cases.Add(new("HP-24e", "R-1 receiver callee: HP-20f correctly classified; the same evidence, and the effect runs once",
                Classified(OpenedReceiver), L("P")) { ExpectedTickCount = 1, JudgesExposure = true });
            Judged("HP-24f", "R-1 plain calls: Pick(a, b) = b + a demands H(k) before G(k), the reverse of their allocation order G, H",
                "Cap(meta r) = r\nF(y) = {\n  open Box.Sub\n  Box = {\n    public Sub = {\n      public G(x) = x + 1\n      public H(x) = x + 2\n      y\n    }\n    0\n  }\n  Inc(x) = x + 1\n  Pick(a, b) = b + a\n  Sel(k) = if(Pick(G(k), H(k)) > 0, Cap(Inc(k)), Cap(Inc(k)))\n  A = Sel(0).Algorithm\n  P = A(5) + 0\n  A(5), P\n}\nF(1)\n", "P");

            // HP-24g…n: THE ADMISSION EVIDENCE AT A PLANNED `.Algorithm` INVOCATION'S RECEIVER (ledger R-1; the
            // openInvocationReceiverConsumptions guards, OpenConsumptionTrace). The planned invocation `Mk(k).Algorithm(5)`
            // (or `(Mk(k).Algorithm)(5)`) inside the cell's computation reads its receiver `Mk(k)` through its plan's ONE
            // retained receiver cell (InvocationReceiverSuspension; Lean NeedInvocationRole.receiver), whose VALUE selects Mk
            // through the open: from the plan's VALUE, its call form, the link's own CALLABLE channel, the falsely exported
            // sibling's establishment (refused until option B),
            // a memoized level; two receivers started in the reverse of their written order, each with its own consulted
            // levels; two receivers with the same evidence in each of two activations (none may be collapsed); and one plan
            // invoked twice, whose shared receiver is read once.
            const string Planned = "Cap(meta r) = r\nF(y) = {\n  open Box.Sub\n  Box = {\n    public Sub = {\n      public Mk(k) = Cap(Inc(k))\n      public H(k) = k\n      y\n    }\n    0\n  }\n  Inc(x) = x + 1\n  Use(f) = f + 0\n  Twice(meta r) = r.Invoke() + r.Invoke()\n  Sel(k) = if(USE > 0, Cap(Inc(k)), Cap(Inc(k)))\n  A = Sel(0).Algorithm\n  P = A(5) + 0\n  {0}\n}\nF(1)\n";
            static string PlannedWith(string use, string rows) => With(Planned.Replace("USE", use, StringComparison.Ordinal), rows);
            Judged("HP-24g", "R-1 invocation receiver: Use(Mk(k).Algorithm(5)) demands the plan, whose receiver cell's VALUE selects Mk through open Box.Sub, cold, with the step Sub",
                PlannedWith("Use(Mk(k).Algorithm(5))", "A(5), P"), "P");
            Judged("HP-24h", "R-1 invocation receiver: the call form (Mk(k).Algorithm)(5) reads the same retained receiver cell",
                PlannedWith("Use((Mk(k).Algorithm)(5))", "A(5), P"), "P");
            Judged("HP-24i", "R-1 invocation receiver: A's CALLABLE is the plan's callee link, whose own channel establishes and demands the receiver cell",
                "Cap(meta r) = r\nF(y) = {\n  open Box.Sub\n  Box = {\n    public Sub = {\n      public Mk(k) = Cap(Inc(k))\n      y\n    }\n    0\n  }\n  Inc(x) = x + 1\n  M(k) = Cap(Mk(k).Algorithm(5))\n  A = M(0).Algorithm\n  P = A(5) + 0\n  A(5), P\n}\nF(1)\n", "P");
            Case("HP-24j", "invocation receiver: the falsely exported sibling establishes the cell, S[6, 6] (refused at the receiver's step Sub until 2026-12-12)",
                MisExposedSource(PlannedWith("Use(Mk(k).Algorithm(5))", "P, A(5)"), "F.P"), "P");
            const string PlannedReceivers = "Cap(meta r) = r\nF(y) = {\n  open Box.Sub\n  Box = {\n    public Sub = {\n      public Mk(k) = Cap(Inc(k))\n      y\n    }\n    0\n  }\n  Inc(x) = x + 1\n  Dec(x) = x - 1\n  Both(f, g) = g + f\n  Sel(k) = {\n    open Lib.Inner\n    Lib = {\n      public Inner = {\n        public Mk2(j) = Cap(Dec(j))\n        k\n      }\n      0\n    }\n    if(Both(Mk(k).Algorithm(5), Mk2(k).Algorithm(5)) > 0, Cap(Inc(0)), Cap(Dec(0)))\n  }\n  A = Sel(0).Algorithm\n  P = A(5) + 0\n  A(5), P\n}\nF(1)\n";
            Judged("HP-24k", "R-1 invocation receivers: Both(f, g) = g + f demands Mk2's plan first, so its receiver (decided at Sel's level) starts before Mk's (Sel's level, then F's)",
                PlannedReceivers, "P");
            Judged("HP-24l", "R-1 invocation receivers: two plans over Mk(k) in each of two activations; Both demands g first; four receivers with pairwise equal evidence",
                "Cap(meta r) = r\nF(y) = {\n  open Box.Sub\n  Box = {\n    public Sub = {\n      public Mk(k) = Cap(Inc(k))\n      y\n    }\n    0\n  }\n  Inc(x) = x + 1\n  Both(f, g) = g + f\n  Sel(k) = if(Both(Mk(k).Algorithm(5), Mk(k).Algorithm(6)) > 0, Cap(Inc(k)), Cap(Inc(k)))\n  A = Sel(0).Algorithm\n  P = A(5) + 0\n  A(5), P\n}\nF(1), F(2)\n", "P");
            // Mk's body ticks once per evaluation: the receiver Mk(k) runs once although the plan runs twice.
            cases.Add(new("HP-24m", "R-1 invocation receiver: Twice invokes one captured plan twice; its one retained receiver cell is read once (one tick)",
                Classified(PlannedWith("Twice(Mk(k).Algorithm(5))", "A(5), P").Replace("public Mk(k) = Cap(Inc(k))",
                    "public Mk(k) = if(tick() >= 0, Cap(Inc(k)), Cap(Inc(k)))", StringComparison.Ordinal)), L("P")) { ExpectedTickCount = 1, JudgesExposure = true });
            Judged("HP-24n", "R-1 invocation receiver: the row's H(1) resolves the level first (memoized in C#), the receiver reuses it",
                PlannedWith("Use(Mk(k).Algorithm(5))", "H(1), A(5), P"), "P");

            // HP-24o…r: THE ADMISSION EVIDENCE AT A SUPPLIED LINK'S DOTTED RECEIVER'S HEAD (ledger R-1; the
            // openReceiverHeadConsumptions guards). `A = Box.Mk(0).Algorithm` supplies the dotted receiver `Box.Mk(0)`, a plan
            // whose VALUE first classifies its route, which resolves the head Box through open Lib.Sub: cold, when the falsely
            // exported sibling establishes the cell (refused at the target's step until option B), two receivers started in the reverse of
            // their written order, and two receivers with the same evidence. Each member route resolves the head again when it
            // executes, in both engines (openReceiverHeadRepeats; ledger R-1, the held member call).
            const string Dotted = "Cap(meta r) = r\nF(y) = {\n  open Lib.Sub\n  Lib = {\n    public Sub = {\n      public Box = { public Mk(k) = Cap(Inc(k)) }\n      y\n    }\n    0\n  }\n  Inc(x) = x + 1\n  A = Box.Mk(0).Algorithm\n  P = A(5) + 0\n  {0}\n}\nF(1)\n";
            Judged("HP-24o", "R-1 receiver head: the receiver Box.Mk(0)'s route resolves Box through open Lib.Sub, cold, with the step Sub",
                With(Dotted, "A(5), P"), "P");
            Case("HP-24p", "receiver head: the falsely exported sibling establishes the cell, and the member route executes, consuming its head again, S[6, 6] (refused at the head's step Sub until 2026-12-12)",
                MisExposedSource(With(Dotted, "P, A(5)"), "F.P"), "P");
            const string DottedReceivers = "Cap(meta r) = r\nF(y) = {\n  open Lib.Sub\n  Lib = {\n    public Sub = {\n      public Box = { public Mk(k) = Cap(Inc(k)) }\n      y\n    }\n    0\n  }\n  Inc(x) = x + 1\n  Dec(x) = x - 1\n  Both(f, g) = if(g(0) + f(0) > 0, Cap(Inc(0)), Cap(Dec(0)))\n  Sel(k) = {\n    open Pkg.Inner\n    Pkg = {\n      public Inner = {\n        public Kit = { public Mk2(j) = Cap(Dec(j)) }\n        k\n      }\n      0\n    }\n    Both(RECEIVERS)\n  }\n  A = Sel(0).Algorithm\n  P = A(5) + 0\n  A(5), P\n}\nF(1)\n";
            Judged("HP-24q", "R-1 receiver heads: Both(f, g) invokes g first, so Kit.Mk2(k)'s route (decided at Sel's level) resolves its head before Box.Mk(k)'s (Sel's level, then F's)",
                DottedReceivers.Replace("RECEIVERS", "Box.Mk(k).Algorithm, Kit.Mk2(k).Algorithm", StringComparison.Ordinal), "P");
            Judged("HP-24r", "R-1 receiver heads: two links over Box.Mk(k), each with its own receiver plan; two head lookups with equal evidence",
                DottedReceivers.Replace("RECEIVERS", "Box.Mk(k).Algorithm, Box.Mk(k).Algorithm", StringComparison.Ordinal), "P");

            // HP-25: AN EARLY ROUTE AND A LATE EXECUTION — THE HELD MEMBER CALL IS CHECKED AGAIN WHEN IT EXECUTES (ledger
            // R-1; owner decision 2026-12-05, Option A). `Hold(v)` holds the dotted plan `Box.Mk(0)` supplied in A's row (an
            // ordinary parameter transports the original plan cell). The falsely exported P reuses A's cell first and takes a
            // lazy position whose VALUE executes the plan; the attached row's A(1) then decides the plan's ROUTE early
            // (`.Arguments`, `.Algorithm` or a loop's setup), consuming Box's selection through open Lib.Sub (step Sub, captured
            // y); the falsely exported Q finally demands the position, executing the plan (its VALUE, or `Invoke()`). The
            // execution's callee phase selects the member path again (C# `Evaluator.ResolvePlannedMember`, Lean
            // `NeedPlan.executeAlong`), and since owner decision 2026-12-12 (option B: an exported calculation inherits nothing
            // from its reader) the selection reads inside F(1) and is admitted in both engines, which publish P and Q. Until
            // option B Q served y's activation detached and the execution was refused at the step — the late refusal of a reader
            // P admitted before the route was decided — so both published P and not Q. Until the owner decision of 2026-12-05
            // these eight were the corpus's reviewed divergences: C# executed over the member its route had selected and
            // returned a value. Their exposure stays FORCED (only P and Q exported), unlike the ordinary-source witness W of
            // `docs/design/experiments/receiver-head/`. HP-25g/h show the same through a local-only MEMBER access (Mk, captured y)
            // instead of an open step. The controls keep one outcome in both engines: the program correctly classified (HP-25i), no early route — the classification itself is
            // late (HP-25j, HP-25l; refused in both until option B), the late execution attached (HP-25k), and a planned `.Algorithm`
            // invocation over a NAME receiver, whose receiver both engines read at execution (HP-25m, refused in both until option
            // B, and HP-25n).
            const string EarlyOpen = "Cap(meta r) = r\nF(y) = {\n  open Lib.Sub\n  Lib = {\n    public Sub = {\n      public Box = { public Mk(k) = k + 1 }\n      y\n    }\n    0\n  }\n  Hold(v) = {\n    G(x) = if(x == 0, [1].map{ n + LATE }, if(x == 1, EARLY, 7))\n    Cap(G(0))\n  }\n  A = Hold(Box.Mk(0)).Algorithm\n  P = A(0)\n  Q = P[0] + 0\n  ROWS\n}\nF(1)\n";
            const string EarlyMember = "Cap(meta r) = r\nF(y) = {\n  Box = { public Mk(k) = if(true, k + 1, y + 0) }\n  Hold(v) = {\n    G(x) = if(x == 0, [1].map{ n + LATE }, if(x == 1, EARLY, 7))\n    Cap(G(0))\n  }\n  A = Hold(Box.Mk(0)).Algorithm\n  P = A(0)\n  Q = P[0] + 0\n  ROWS\n}\nF(1)\n";
            const string EarlyName = "Cap(meta r) = r\nF(y) = {\n  open Lib.Sub\n  Lib = {\n    public Sub = {\n      public R = Cap(Inc(1))\n      y\n    }\n    0\n  }\n  Inc(x) = x + 1\n  Hold(v) = {\n    G(x) = if(x == 0, [1].map{ n + LATE }, if(x == 1, EARLY, 7))\n    Cap(G(0))\n  }\n  A = Hold(R.Algorithm(5)).Algorithm\n  P = A(0)\n  Q = P[0] + 0\n  ROWS\n}\nF(1)\n";
            static string Early(string template, string early, string late, string rows = "P, A(1), Q")
                => template.Replace("EARLY", early, StringComparison.Ordinal).Replace("LATE", late, StringComparison.Ordinal)
                    .Replace("ROWS", rows, StringComparison.Ordinal);
            const string ArgumentsEarly = "Cap(v).Arguments.count";
            const string AlgorithmEarly = "Cap(v).Algorithm(5)";
            const string LoopEarly = "repeat(v, 2)";
            const string ValueLate = "v";
            const string InvokeLate = "Cap(v).Invoke()";
            // Each witness is an ordinary comparable case; its reviewed outcome (Lean's value, P and Q published once each; until
            // option B Lean's refusal at the execution's step, P published once, Q never) is required of C# by
            // HostParentDifferentialTests.HeldMemberCallWitnesses.
            Case("HP-25a", "held member call: A(1) reads the held plan's .Arguments early (route decided, Box consumed); Q's demand of P's position runs the plan's VALUE, which selects Box again, admitted (refused at Sub until 2026-12-12)",
                MisExposedSource(Early(EarlyOpen, ArgumentsEarly, ValueLate), "F.P", "F.Q"), "P", "Q");
            Case("HP-25b", "held member call: the same early .Arguments; Q's demand runs Invoke() of the held plan, admitted (refused at Sub until 2026-12-12)",
                MisExposedSource(Early(EarlyOpen, ArgumentsEarly, InvokeLate), "F.P", "F.Q"), "P", "Q");
            Case("HP-25c", "held member call: A(1) invokes the held plan's .Algorithm early (route, then its callee cell's projection); Q runs the plan's VALUE, admitted (refused at Sub until 2026-12-12)",
                MisExposedSource(Early(EarlyOpen, AlgorithmEarly, ValueLate), "F.P", "F.Q"), "P", "Q");
            Case("HP-25d", "held member call: the same early .Algorithm; Q runs Invoke(), admitted (refused at Sub until 2026-12-12)",
                MisExposedSource(Early(EarlyOpen, AlgorithmEarly, InvokeLate), "F.P", "F.Q"), "P", "Q");
            Case("HP-25e", "held member call: A(1) runs repeat(v, 2), whose setup selects the member early without recording the route (C2-1; its rounds project the callee); Q classifies the route and runs the plan's VALUE, admitted (refused at Sub until 2026-12-12)",
                MisExposedSource(Early(EarlyOpen, LoopEarly, ValueLate), "F.P", "F.Q"), "P", "Q");
            Case("HP-25f", "held member call: the same early loop setup; Q classifies the route and runs Invoke(), admitted (refused at Sub until 2026-12-12)",
                MisExposedSource(Early(EarlyOpen, LoopEarly, InvokeLate), "F.P", "F.Q"), "P", "Q");
            Case("HP-25g", "held member call through a local-only MEMBER access (Box.Mk, Mk captured y; no open): early .Arguments, the plan's VALUE late, admitted (refused at Mk until 2026-12-12)",
                MisExposedSource(Early(EarlyMember, ArgumentsEarly, ValueLate), "F.P", "F.Q"), "P", "Q");
            Case("HP-25h", "held member call through the local-only member access: early .Arguments, Invoke() late, admitted (refused at Mk until 2026-12-12)",
                MisExposedSource(Early(EarlyMember, ArgumentsEarly, InvokeLate), "F.P", "F.Q"), "P", "Q");
            Judged("HP-25i", "R-1 held member call control: HP-25a correctly classified keeps S[L[2], 1, 2] in both engines",
                Early(EarlyOpen, ArgumentsEarly, ValueLate), "P", "Q");
            Case("HP-25j", "held member call control: no early route; Q's demand classifies the route itself and executes it, admitted (both engines refused that first consumption at Sub until 2026-12-12)",
                MisExposedSource(Early(EarlyOpen, "7", ValueLate), "F.P", "F.Q"), "P", "Q");
            Case("HP-25k", "R-1 held member call control: the early route, then the ROW demands P's position attached; nothing detached is served and both engines return S[L[2], 1, 2]",
                MisExposedSource(Early(EarlyOpen, ArgumentsEarly, ValueLate, "P, A(1), P[0]"), "F.P", "F.Q"), "P", "Q");
            Case("HP-25l", "held member call control: no early route through the member access; Q's classification and execution are admitted (refused at Mk until 2026-12-12)",
                MisExposedSource(Early(EarlyMember, "7", ValueLate), "F.P", "F.Q"), "P", "Q");
            Case("HP-25m", "early route over a NAME receiver (R.Algorithm(5)): both engines read the receiver R twice at the late execution, admitted (refused at Sub until 2026-12-12)",
                MisExposedSource(Early(EarlyName, ArgumentsEarly, ValueLate), "F.P", "F.Q"), "P", "Q");
            Judged("HP-25n", "R-1 early route over a NAME receiver, correctly classified: S[L[7], 1, 7] in both engines",
                Early(EarlyName, ArgumentsEarly, ValueLate), "P", "Q", "R");

            // HP-25o…t: THE HELD MEMBER CALL FROM ORDINARY SOURCE (owner decision 2026-12-05, Option A). The witness W of the
            // tracked replay docs/design/experiments/receiver-head/ (HeldMemberCallWitness, verbatim) under the front end's own
            // classification (`Judged`: Lean's exposure judgment agrees with it), unlike HP-25a…h, whose exposure is forced.
            // `A(1)` inspects the held `Box.Mk(5)`'s argument count while F(1) is attached, which selects `Mk` and records the
            // read; `B(2)`'s exported Q then executes the held call, and that execution's own selection of `Mk` is admitted
            // (HP-25o). Without the early inspection the first selection, under Q, is admitted too (HP-25p, WC1); a final
            // attached read executes it (HP-25q, WC2). The repeated invocation runs the SAME held call by `Invoke()` at A(1)
            // and again under Q — one access check per execution, not per plan (HP-25r); its control reads both attached
            // (HP-25s); through the opened path every execution's head read is observable (HP-25t). Until owner decision
            // 2026-12-12 (option B) Q served the detached F(1), and the selections under Q were refused (HP-25o, p, r, t).
            const string RepeatedInvocation = "[Cap(v).Invoke()]";
            static string Repeated(string witness) => witness.Replace("[v]", RepeatedInvocation, StringComparison.Ordinal)
                .Replace("Cap(v).Arguments.count", "Cap(v).Invoke()", StringComparison.Ordinal);
            static string AttachedLast(string witness) => witness.Replace(", B(2)\n", ", B(1)[0]\n", StringComparison.Ordinal);
            Judged("HP-25o", "held member call W (ordinary source): A(1) selects Box.Mk attached; B(2)'s Q executes the held call, and its own selection of Mk is admitted (refused until 2026-12-12)",
                HeldMemberCallWitness, "P", "Q");
            Judged("HP-25p", "held member call WC1: without the early inspection (A(0) for A(1)) the first selection of Mk, under Q, is admitted (refused until 2026-12-12)",
                HeldMemberCallWitness.Replace("B(1), A(1)", "B(1), A(0)", StringComparison.Ordinal), "P", "Q");
            Judged("HP-25q", "R-1 held member call WC2: the final read B(1)[0] executes the held call attached and returns the value",
                AttachedLast(HeldMemberCallWitness), "P", "Q");
            Judged("HP-25r", "held member call, repeated invocation: Invoke() runs the held call at A(1), then again under Q, admitted (refused at Mk until 2026-12-12)",
                Repeated(HeldMemberCallWitness), "P", "Q");
            Judged("HP-25s", "R-1 held member call, repeated invocation control: both invocations attached return the value",
                AttachedLast(Repeated(HeldMemberCallWitness)), "P", "Q");
            Judged("HP-25t", "held member call, repeated invocation through open Lib.Sub: each execution reads Box again, at A(1) and under Q, all admitted (refused at Sub under Q until 2026-12-12)",
                Repeated(HeldMemberCallWitness).Replace(HeldMemberLine, HeldOpenLines, StringComparison.Ordinal), "P", "Q");

            // HP-25u: THE REPLAY'S WC4, TRACKED (December 2026; docs/design/experiments/receiver-head/, Sources.cs
            // EarlyBeforeAdmission): W with B(1) and A(1) exchanged. A(1) classifies the held DOT FORM Box.Mk(5) while F(1) is
            // attached; its member route selects Mk, a consumption, and records Mk's read of F(1)'s y on A's retained cell
            // (ledger R-1; unlike the argumentless `.Algorithm` route check, which records nothing: HP-32a and its portable
            // case). B(1) then evaluates the exported P = A(0), which reads A's cell inside F(1) since owner decision
            // 2026-12-12 (option B); until then it detached that activation, and both engines refused the reuse of A with the
            // reason of a named alias, [A, exported, namedAliasReuse] (owner decision 2026-12-07), before P or Q published.
            // The member-route counterpart of HP-32g's dot form (portable case algorithm-route-dot-form-reuses-the-binding).
            Judged("HP-25u", "held member call WC4: A(1) selects Box.Mk attached before B(1); P's exported calculation then reads A's retained binding inside F(1) (refused [A, exported, namedAliasReuse] before any publication until 2026-12-12)",
                HeldMemberCallWitness.Replace("B(1), A(1)", "A(1), B(1)", StringComparison.Ordinal), "P", "Q");

            // HP-25v/w: TWO HELD PLANS OF IDENTICAL TEXT IN ONE CONTEXT (December 2026; TwoHeldPlansWitness). Two written
            // Box.Mk(5) calls supplied to one Hold(v, w) call: two cells, one context, one path text. Their decisions interleave —
            // the first's route at A(1), the second's route and execution at B(1)[1], the first's execution under Q — so a held
            // plan event is attributed to its cell, not to its context and path text (HeldPlanEventTrace: the enclosing
            // evaluator call that names the cell). Through the member access (HP-25v) and through open Lib.Sub, where each of
            // the four decisions consumes Box's selection (HP-25w), the first's execution is admitted (until option B refused,
            // at Mk and at Sub).
            Judged("HP-25v", "two held plans of identical text in one context: the first's route at A(1), the second's route and execution at B(1)[1], the first's execution under Q, admitted (refused at Mk until 2026-12-12)",
                TwoHeldPlansWitness, "P", "Q");
            Judged("HP-25w", "two held plans of identical text in one context through open Lib.Sub: the same four decisions each consume Box's selection; the first's execution under Q is admitted (refused at Sub until 2026-12-12)",
                TwoHeldPlansWitness.Replace(HeldMemberLine, HeldOpenLines, StringComparison.Ordinal), "P", "Q");

            // HP-25x: THE WINDOWS OF THE EVIDENCE JOIN (2026-12-09; HeldPlanWindowWitness). The held plan reads Box as F's own
            // member, so none of its decisions consumes a selection; an ordinary read of another Box, opened in the root
            // function Z, is consumed inside A's computation, last before the route's classification and, one window earlier,
            // last before the callee cell's projection. Each event owns only its own window's last consumption at its own site,
            // so the held plan's evidence is empty in both engines; a join that never resets its window, or that ignores the
            // site, gives that read to the projection or to the route.
            Judged("HP-25x", "held member call through F's own member Box beside an ordinary read of an opened Box in A's computation: the route, the callee projection and the execution under Q, admitted (refused at Mk until 2026-12-12), own no consumption",
                HeldPlanWindowWitness, "P", "Q");

            // HP-26: THE ADMISSION EVIDENCE AT THREE FURTHER RECEIVER SHAPES (ledger R-1; the openReceiverHeadConsumptions and
            // openInvocationReceiverConsumptions guards, December 2026). A supplied link's dotted receiver whose head is reached
            // through ARGUMENTLESS edges first (`Lib.Box.Mk(0)`: the route resolves the path from its head Lib through open
            // Pkg.Sub, and the member route's execution consumes Lib again — openReceiverHeadRepeats); a planned invocation whose receiver
            // is a DOTTED CALL (`Box.Mk(k).Algorithm(5)`: its identity is its carrier, so the receiver evaluates the call inside
            // its memberless dot carrier, whose head lookup consumes Box once; `Lib.Box.Mk(k)` through its prefix); and one
            // whose receiver is a NAME (`R.Algorithm(5)`: the receiver read consumes R twice in both engines — its identity,
            // then its value — after the plan's route consumed it once at the plain route-head site). Cold, the falsely exported
            // sibling first (refused until option B), two receivers started in the reverse of their written order, and two equal lookups.
            const string Prefixed = "Cap(meta r) = r\nF(y) = {\n  open Pkg.Sub\n  Pkg = {\n    public Sub = {\n      public Lib = { public Box = { public Mk(k) = Cap(Inc(k)) } }\n      y\n    }\n    0\n  }\n  Inc(x) = x + 1\n  A = Lib.Box.Mk(0).Algorithm\n  P = A(5) + 0\n  {0}\n}\nF(1)\n";
            Judged("HP-26a", "R-1 receiver head through a prefix: the route of Lib.Box.Mk(0) resolves the path from Lib through open Pkg.Sub, cold, with the step Sub",
                With(Prefixed, "A(5), P"), "P");
            Case("HP-26b", "receiver head through a prefix: the falsely exported sibling establishes the cell, S[6, 6] (refused at the head's step Sub until 2026-12-12)",
                MisExposedSource(With(Prefixed, "P, A(5)"), "F.P"), "P");
            const string PrefixedReceivers = "Cap(meta r) = r\nF(y) = {\n  open Pkg.Sub\n  Pkg = {\n    public Sub = {\n      public Lib = { public Box = { public Mk(k) = Cap(Inc(k)) } }\n      y\n    }\n    0\n  }\n  Inc(x) = x + 1\n  Dec(x) = x - 1\n  Both(f, g) = if(g(0) + f(0) > 0, Cap(Inc(0)), Cap(Dec(0)))\n  Sel(k) = {\n    open Lib2.Inner\n    Lib2 = {\n      public Inner = {\n        public Kit = { public Tool = { public Mk2(j) = Cap(Dec(j)) } }\n        k\n      }\n      0\n    }\n    Both(RECEIVERS)\n  }\n  A = Sel(0).Algorithm\n  P = A(5) + 0\n  A(5), P\n}\nF(1)\n";
            Judged("HP-26c", "R-1 receiver heads through prefixes: Both(f, g) invokes g first, so Kit.Tool.Mk2(k)'s route (Sel's level) resolves its head before Lib.Box.Mk(k)'s (Sel's level, then F's)",
                PrefixedReceivers.Replace("RECEIVERS", "Lib.Box.Mk(k).Algorithm, Kit.Tool.Mk2(k).Algorithm", StringComparison.Ordinal), "P");
            Judged("HP-26d", "R-1 receiver heads through prefixes: two links over Lib.Box.Mk(k), two head lookups with equal evidence",
                PrefixedReceivers.Replace("RECEIVERS", "Lib.Box.Mk(k).Algorithm, Lib.Box.Mk(k).Algorithm", StringComparison.Ordinal), "P");
            const string DottedCall = "Cap(meta r) = r\nF(y) = {\n  open Lib.Sub\n  Lib = {\n    public Sub = {\n      public Box = { public Mk(k) = Cap(Inc(k)) }\n      y\n    }\n    0\n  }\n  Inc(x) = x + 1\n  Use(f) = f + 0\n  Sel(k) = if(Use(Box.Mk(k).Algorithm(5)) > 0, Cap(Inc(k)), Cap(Inc(k)))\n  A = Sel(0).Algorithm\n  P = A(5) + 0\n  {0}\n}\nF(1)\n";
            Judged("HP-26e", "R-1 dotted-call invocation receiver: the receiver Box.Mk(k) is evaluated inside its dot carrier, whose head lookup selects Box through open Lib.Sub, cold, with the step Sub",
                With(DottedCall, "A(5), P"), "P");
            Case("HP-26f", "dotted-call invocation receiver: the falsely exported sibling establishes the cell, S[6, 6] (refused at the head's step Sub until 2026-12-12)",
                MisExposedSource(With(DottedCall, "P, A(5)"), "F.P"), "P");
            const string InvocationReceivers = "Cap(meta r) = r\nF(y) = {\n  open Lib.Sub\n  Lib = {\n    public Sub = {\n      public Box = { public Mk(k) = Cap(Inc(k)) }\n      public R = Cap(Inc(1))\n      y\n    }\n    0\n  }\n  Inc(x) = x + 1\n  Dec(x) = x - 1\n  Both(f, g) = g + f\n  Sel(k) = {\n    open Pkg.Inner\n    Pkg = {\n      public Inner = {\n        public Kit = { public Mk2(j) = Cap(Dec(j)) }\n        public R2 = Cap(Dec(1))\n        k\n      }\n      0\n    }\n    if(Both(RECEIVERS) > 0, Cap(Inc(0)), Cap(Dec(0)))\n  }\n  A = Sel(0).Algorithm\n  P = A(5) + 0\n  A(5), P\n}\nF(1)\n";
            Judged("HP-26g", "R-1 dotted-call invocation receivers: Both(f, g) = g + f demands Kit.Mk2(k)'s plan first, so its receiver (Sel's level) starts before Box.Mk(k)'s (Sel's level, then F's)",
                InvocationReceivers.Replace("RECEIVERS", "Box.Mk(k).Algorithm(5), Kit.Mk2(k).Algorithm(6)", StringComparison.Ordinal), "P");
            Judged("HP-26h", "R-1 dotted-call invocation receiver through a prefix: the carrier of Lib.Box.Mk(k) looks Lib up through open Pkg.Sub",
                "Cap(meta r) = r\nF(y) = {\n  open Pkg.Sub\n  Pkg = {\n    public Sub = {\n      public Lib = { public Box = { public Mk(k) = Cap(Inc(k)) } }\n      y\n    }\n    0\n  }\n  Inc(x) = x + 1\n  Use(f) = f + 0\n  Sel(k) = if(Use(Lib.Box.Mk(k).Algorithm(5)) > 0, Cap(Inc(k)), Cap(Inc(k)))\n  A = Sel(0).Algorithm\n  P = A(5) + 0\n  A(5), P\n}\nF(1)\n", "P");
            const string NameReceiver = "Cap(meta r) = r\nF(y) = {\n  open Lib.Sub\n  Lib = {\n    public Sub = {\n      public R = Cap(Inc(1))\n      y\n    }\n    0\n  }\n  Inc(x) = x + 1\n  Use(f) = f + 0\n  Sel(k) = if(Use(R.Algorithm(5)) > 0, Cap(Inc(k)), Cap(Inc(k)))\n  A = Sel(0).Algorithm\n  P = A(5) + 0\n  {0}\n}\nF(1)\n";
            Judged("HP-26i", "R-1 name invocation receiver: the plan's route consumes R (the plain route-head site), then its receiver read consumes R twice — identity, then value — cold, with the step Sub",
                With(NameReceiver, "A(5), P"), "P", "R");
            Case("HP-26j", "name invocation receiver: the falsely exported sibling's plan route and both receiver reads, S[6, 6] (the route was refused at Sub before any receiver read until 2026-12-12)",
                MisExposedSource(With(NameReceiver, "P, A(5)"), "F.P"), "P", "R");
            Judged("HP-26k", "R-1 name invocation receivers: Both(f, g) = g + f reads R2 (Sel's level) before R (Sel's level, then F's), each twice",
                InvocationReceivers.Replace("RECEIVERS", "R.Algorithm(5), R2.Algorithm(6)", StringComparison.Ordinal), "P", "R", "R2");
            Judged("HP-26l", "R-1 name invocation receiver: both lookups of R are admitted before its VALUE divides by zero",
                With(NameReceiver.Replace("public R = Cap(Inc(1))", "public R = 1 div 0", StringComparison.Ordinal), "A(5), P"), "P", "R");

            // HP-27: THE PLAIN SITES' DEMAND ORDER (ledger R-1; the openPlainCallConsumptions and openPlainRouteConsumptions
            // guards, December 2026). A plain supplied plan — no supplied link's receiver — is demanded whenever its consumer
            // needs it, so its consuming lookup runs in DEMAND order, which Lean's breakpoint replays observe and the final
            // heap's allocation order does not record. Plain calls: three cells over G, G, H demanded as b, c, a — the second G
            // first, so two equal lookups around H, against the allocation order G, G, H (HP-27a); HP-24f's calls with the
            // falsely exported sibling establishing the cell, H then G (HP-27b; refused at H's step before G was demanded until
            // option B). Plain route
            // heads: three planned invocations over the NAME receivers R, R2, R demanded as g, h, f — R2's route first, then the
            // second R's, then the first R's — each route consumed once and each receiver read twice at the invocation
            // receiver site (HP-27c).
            const string PlainCalls = "Cap(meta r) = r\nF(y) = {\n  open Box.Sub\n  Box = {\n    public Sub = {\n      public G(x) = x + 1\n      public H(x) = x + 2\n      y\n    }\n    0\n  }\n  Inc(x) = x + 1\n  PICK\n  Sel(k) = if(CALL > 0, Cap(Inc(k)), Cap(Inc(k)))\n  A = Sel(0).Algorithm\n  P = A(5) + 0\n  {0}\n}\nF(1)\n";
            static string PlainCallsWith(string pick, string call, string rows)
                => With(PlainCalls.Replace("PICK", pick, StringComparison.Ordinal).Replace("CALL", call, StringComparison.Ordinal), rows);
            Judged("HP-27a", "R-1 plain calls: Pick3(a, b, c) = b + c + a demands the second G(k), then H(k), then the first G(k): two equal lookups around H, against the allocation order G, G, H",
                PlainCallsWith("Pick3(a, b, c) = b + c + a", "Pick3(G(k), G(k), H(k))", "A(5), P"), "P");
            Case("HP-27b", "plain calls: the falsely exported sibling establishes the cell; H(k), demanded first, then G(k), S[6, 6] (H(k) was refused at its step Sub and G(k) never demanded until 2026-12-12)",
                MisExposedSource(PlainCallsWith("Pick(a, b) = b + a", "Pick(G(k), H(k))", "P, A(5)"), "F.P"), "P");
            Judged("HP-27c", "R-1 plain route heads: Tri(f, g, h) = g + h + f classifies R2.Algorithm(6) first, then R.Algorithm(7), then R.Algorithm(5): routes R2, R, R against the allocation order R, R2, R",
                "Cap(meta r) = r\nF(y) = {\n  open Lib.Sub\n  Lib = {\n    public Sub = {\n      public R = Cap(Inc(1))\n      y\n    }\n    0\n  }\n  Inc(x) = x + 1\n  Dec(x) = x - 1\n  Tri(f, g, h) = g + h + f\n  Sel(k) = {\n    open Pkg.Inner\n    Pkg = {\n      public Inner = {\n        public R2 = Cap(Dec(1))\n        k\n      }\n      0\n    }\n    if(Tri(R.Algorithm(5), R2.Algorithm(6), R.Algorithm(7)) > 0, Cap(Inc(0)), Cap(Dec(0)))\n  }\n  A = Sel(0).Algorithm\n  P = A(5) + 0\n  A(5), P\n}\nF(1)\n",
                "P", "R", "R2");
            Judged("HP-27d", "R-1 name receivers: .Arguments classifies g before f, then f's receiver is read before g's",
                InvocationReceivers
                    .Replace("Both(f, g) = g + f", "Both(f, g) = Cap(g).Arguments.count + f + g", StringComparison.Ordinal)
                    .Replace("RECEIVERS", "R2.Algorithm(6), R.Algorithm(5)", StringComparison.Ordinal), "P", "R", "R2");

            // HP-28: EACH Invoke() EXECUTION'S CALLEE (ledger R-1; the openInvokeCalleeConsumptions guards, December 2026). A plan
            // captured in A's retained cell's computation is executed by R.Invoke() — every execution re-reads its callee through
            // open Box.Sub (step Sub, captured y), in the plan's own context — beside the reads that happen ONCE per plan: the
            // memoized VALUE (the plain-call site), the callee cell's memoized projection (the supplied-name site), the route's
            // classification (the plain route-head site) and an .Algorithm route's receiver (the planned-invocation receiver
            // site). Every compared callee ticks once per execution, after its lookup: the run's tick() counter numbers the
            // executions, which is how Lean's breakpoint replays order them, and each case's tick guard pins how many ran. Two
            // executions of one plan (HP-28a), interleaved with the VALUE (HP-28b, HP-28h), of two plans interleaved (HP-28c),
            // around the callee cell's projection (HP-28d), on the extension route after its one classification (HP-28e),
            // when the falsely exported sibling establishes the cell (HP-28f; refused at the first execution until 2026-12-12),
            // and the .Algorithm route, whose executions read no callee afresh (HP-28g).
            const string InvokePlans = "Cap(meta r) = r\nF(y) = {\n  open Box.Sub\n  Box = {\n    public Sub = {\n      public G(x) = x + tick()\n      public H(x) = x + 2 + tick()\n      public V = 7\n      public Ext(a, b) = b + tick()\n      public R = Cap(Inc(1))\n      y\n    }\n    0\n  }\n  Inc(x) = x + 1\n  USE\n  Sel(k) = if(CALL > 0, Cap(Inc(k)), Cap(Inc(k)))\n  A = Sel(0).Algorithm\n  P = A(5) + 0\n  {0}\n}\nF(1)\n";
            static string InvokePlansWith(string use, string call, string rows)
                => With(InvokePlans.Replace("USE", use, StringComparison.Ordinal).Replace("CALL", call, StringComparison.Ordinal), rows);
            const string Twice = "Twice(meta r) = r.Invoke() + r.Invoke()";
            cases.Add(new("HP-28a", "R-1 invoke callee: Twice runs one captured plan G(k) twice; each execution reads G afresh (two equal lookups, two ticks)",
                Classified(InvokePlansWith(Twice, "Twice(G(k))", "A(5), P")), L("P")) { ExpectedTickCount = 2, JudgesExposure = true });
            cases.Add(new("HP-28b", "R-1 invoke callee: Invoke(), the VALUE, Invoke(), the VALUE again — G read twice by the executions and once by the memoized VALUE (three ticks)",
                Classified(InvokePlansWith("Mix(v) = Cap(v).Invoke() + v + Cap(v).Invoke() + v", "Mix(G(k))", "A(5), P")), L("P")) { ExpectedTickCount = 3, JudgesExposure = true });
            cases.Add(new("HP-28c", "R-1 invoke callees: g, h, g executions of two plans interleave G, H, G against the allocation order G, H",
                Classified(InvokePlansWith("Inter(meta g, meta h) = g.Invoke() + h.Invoke() + g.Invoke()", "Inter(G(k), H(k))", "A(5), P")), L("P")) { ExpectedTickCount = 3, JudgesExposure = true });
            cases.Add(new("HP-28d", "R-1 invoke callee: two executions around two calls of the projected callee cell, whose projection reads G once (four ticks)",
                Classified(InvokePlansWith("Proj(meta r) = r.Invoke() + r.Algorithm(5) + r.Invoke() + r.Algorithm(6)", "Proj(G(k))", "A(5), P")), L("P")) { ExpectedTickCount = 4, JudgesExposure = true });
            cases.Add(new("HP-28e", "R-1 invoke callee on the extension route: the first execution classifies V.Ext(k) (V once), each execution reads Ext afresh",
                Classified(InvokePlansWith(Twice, "Twice(V.Ext(k))", "A(5), P")), L("P")) { ExpectedTickCount = 2, JudgesExposure = true });
            // Two ticks, as HP-28a: the falsely exported sibling establishes the cell inside F(1)'s activation, and each of
            // Twice's two executions reads G afresh and ticks once; the row's A(5) reads the cell P's calculation established.
            cases.Add(new("HP-28f", "invoke callee: the falsely exported sibling establishes the cell; both executions read G afresh, two ticks (the first was refused at its step Sub until 2026-12-12)",
                MisExposedSource(InvokePlansWith(Twice, "Twice(G(k))", "P, A(5)"), "F.P"), L("P")) { ExpectedTickCount = 2 });
            cases.Add(new("HP-28g", "R-1 invoke control: two executions of an .Algorithm-route plan read no callee afresh; its route reads R once and its retained receiver R twice",
                Classified(InvokePlansWith(Twice, "Twice(R.Algorithm(5))", "A(5), P")), L("P", "R")) { ExpectedTickCount = 0, JudgesExposure = true });
            cases.Add(new("HP-28h", "R-1 invoke callee: the VALUE first (G once, memoized), then one execution reads G afresh (two ticks)",
                Classified(InvokePlansWith("Mix2(v) = v + Cap(v).Invoke() + v", "Mix2(G(k))", "A(5), P")), L("P")) { ExpectedTickCount = 2, JudgesExposure = true });

            // HP-29 to HP-31: SOURCE WITNESSES OF THREE ALIAS STUDIES, ON MATCHED INPUTS (December 2026). Each program but the
            // host-built HP-29c (below) is the front end's own classification of ordinary source (`JudgesExposure`: the artifact
            // also guards Lean's exposure judgment on it), and the generated guards compare only what both engines observe: the outcome, the structured
            // error, the value's identity, the published entries and, for the R-1 family HP-29, the consumed open selections.
            // Each study's engine-internal evidence is kept apart and labelled with its one engine: Lean's runtime-declaration
            // counter for HP-30 (HostParentDifferentialTests.RuntimeDeclarationWitnesses, LEAN ONLY guards) and C#'s retries and
            // chase work for HP-31, whose chases park no longer since owner decision C2-1
            // (HostParentDifferentialTests.ParkedChaseWitnesses_RetryWithoutParking_SinceRouteDecisionsProjectNothing, C# ONLY).

            // HP-29: R-1, A RETAINED ALIAS WITH NO PROPERTY OF ITS OWN (the propertyless-alias refusal's source witness S6).
            // The root row's `X.Algorithm(0)` first establishes the cell of the inline block `{ y.M }`, whose computation reads
            // F's y; `B(1)` then evaluates F's exported P, whose `X.Algorithm(5)` reads that cell. Since owner decision
            // 2026-12-12 (option B: an exported calculation inherits nothing from its reader) the read is inside F's call and
            // gives a value, in both row orders. Until then it reused the cell under F's detached activation and was refused
            // with `aliasReuseRefusal`'s placeholder payload (`an enclosing call`, `alias`, conditional) and its own reason,
            // `unnamedAliasReuse` (owner decision of 2026-12-04), and the control, which puts the exported reader first, was
            // refused where its read of y occurred (unknownName y). HP-29c is host-built: a conditional member whose refusal
            // has the payload's description, name and exposure, and the exposure reason, which adds no name to the shared payload.
            Judged("HP-29a", "S6: the exported reader reuses a retained alias cell with no property of its own and reads it, S[7, 1, 6] (refused with the placeholder payload (alias, conditional) and the reason unnamedAliasReuse until 2026-12-12)",
                UnnamedAliasReuse, "P", "X");
            Judged("HP-29b", "S6 control: the exported reader first establishes the cell itself and reads y inside F's call, S[7, 6, 1] (unknownName y until 2026-12-12)",
                UnnamedAliasReaderFirst, "P", "X");
            cases.Add(new("HP-29c", "R-1 S6 collision control: a host-built conditional family named `an enclosing call` declares `alias` in its branch; reading it is refused with S6's description, name and exposure and the exposure reason (alias, conditional)",
                ConditionalMemberWithTheUnnamedAliasFields(), L<string>()));

            // HP-30: THE VALUE TERMINAL'S SECOND CHASE OVER A DOT-RESULT RECEIVER (Lean 18's coverage gap SRC_STATE). The bare
            // VALUE read `A` of the runtime-target alias `A = Box.Mk(5).Algorithm` resolves its terminal by two chases (Lean
            // `EvalBody.resolveAliasValueTarget`: the VALUE chase, then the reference-only static chase; C#
            // `ResolveAliasValueTerminal`). Each decides the `.Algorithm` route over the DOT-RESULT receiver `Box.Mk(5)`, and in
            // Lean that decision identifies a runtime algorithm (`identifyRuntimeAlgorithm`), so the second chase changes the
            // evaluator state; so does the binding cell's own computation of the link, once. The inert control's CALL receiver
            // `Cap(Seven())` selects the intrinsic route without minting a runtime declaration. HP-30c reads A twice:
            // the second read reuses the cell and repeats the terminal's two chases. Both engines read 7 each time.
            const string DotResultLink = "Cap(meta r) = r\nSeven = 7\nBox = { public Mk(k) = Cap(Seven()) }\nA = RECEIVER.Algorithm\nROWS\n";
            static string DotResultLinkWith(string receiver, string rows)
                => DotResultLink.Replace("RECEIVER", receiver, StringComparison.Ordinal).Replace("ROWS", rows, StringComparison.Ordinal);
            Judged("HP-30a", "SRC_STATE: a VALUE read of an .Algorithm alias over the dot-result receiver Box.Mk(5); both chases decide its route",
                DotResultLinkWith("Box.Mk(5)", "A"), "A", "Seven");
            Judged("HP-30b", "SRC_NOSTATE control: the same VALUE read over the call receiver Cap(Seven()), with no runtime declaration minted in Lean",
                DotResultLinkWith("Cap(Seven())", "A"), "A", "Seven");
            Judged("HP-30c", "SRC_STATE read twice: the second VALUE read reuses A's binding cell and repeats only the terminal's two chases",
                DotResultLinkWith("Box.Mk(5)", "A, A"), "A", "Seven");

            // HP-31: LINK CHAINS AND ALIAS CHASES UNDER NESTED ACTIVATIONS (the alias-chase-key activation experiment's
            // targeted fixtures, `docs/design/experiments/alias-chase-key/AliasChaseKeyCensus.cs`, copied verbatim). Lean keys a
            // chase visit by the activation of every level of the alias's declaring chain, C# by the nearest one. HP-31a is a root
            // `.Algorithm` link chain and HP-31b/c are chains under two activated levels; on the asynchronous twin their
            // resolutions retry and park no chase (C# only; CallableAliasBindingIndirectionTests.ParkedChaseCases pins programs
            // whose chases do park). HP-31d chases a static block's alias under three activated levels, the deepest the
            // experiment met. The keys themselves are compared by that experiment, not here.
            Judged("HP-31a", "activation experiment link-chain: five root .Algorithm links over Box, whose V(1) supplies a zero-parameter V (arity)",
                "Box = {\n  public M = Box\n  public V = 7\n  V(1)\n}\nA6 = Box\nA5 = A6.Algorithm\nA4 = A5.Algorithm\nA3 = A4.Algorithm\nA2 = A3.Algorithm\n" +
                "A1 = A2.Algorithm\nA1", "Box", "V");
            Judged("HP-31b", "activation experiment nested-route-reuse: reading the .Algorithm link chain under F(10) and W(1) fails with missing output",
                "Box = {\n  public M = Box\n  public V = 7\n}\nF(x) = {\n  W(k) = {\n    A3 = Box\n    A2 = A3.Algorithm\n    A1 = A2.Algorithm\n    A1.V + k + x\n  }\n" +
                "  W(1) + W(2)\n}\nF(10) + F(20)", "Box", "V");
            Judged("HP-31c", "activation experiment nested-link-chain: Box and its .Algorithm link chain declared under two activated levels, F(x) and G(y) (missing output)",
                "F(x) = {\n  G(y) = {\n    Box = {\n      public M = Box\n      public V = 7\n    }\n    A4 = Box\n    A3 = A4.Algorithm\n    A2 = A3.Algorithm\n" +
                "    A1 = A2.Algorithm\n    A1.V + x + y\n  }\n  G(1) + G(2)\n}\nF(1) + F(2)", "Box", "V");
            Judged("HP-31d", "activation experiment three-levels: a static block's alias S.A of H(z) under three activated levels, F(x), G(y) and K(w), called twice in eight activations",
                "F(x) = {\n  G(y) = {\n    K(w) = {\n      H(z) = z + x + y + w\n      S = {\n        A = H\n      }\n      S.A(1) + S.A(2)\n    }\n    K(1) + K(2)\n  }\n" +
                "  G(1) + G(2)\n}\nF(10) + F(20)", "S");

            // HP-32: THE `.Algorithm` ROUTE CLASSIFICATION RECORDS NOTHING (ledger R-1; owner decision 2026-12-04, the
            // witness AR-R1 of docs/design/experiments/algorithm-route-admission.md). Deciding whether the argumentless edge
            // of the held call form `(Box.Algorithm)(5)` denotes the declared member or the intrinsic performs the ordinary
            // lookup, access check and route selection, and leaves A's retained cell's recorded reads unchanged; the access
            // is recorded where the member is consumed. The exported reader reuses A and publishes P in HP-32a. In
            // HP-32b, Q's later exported calculation consumes `Box.Algorithm` after P was published. The argument
            // index (HP-32c), zero-round loop setup (HP-32d) and second exported reader (HP-32e) all permit reuse.
            // The VALUE `v + 0` consumes the member in HP-32f. The direct dot form `Box.Algorithm(5)` records it with
            // its member route in HP-32g (Lean `classifyPlanRouteWith`'s `.dot` arm). Since owner decision 2026-12-12
            // (option B: an exported calculation inherits nothing from its reader) HP-32b, f and g give values; until then
            // Q's detached evaluation was refused at `Box.Algorithm` (HP-32b), and HP-32f/g refused reuse and published
            // nothing. HP-32h/i check the argument count and division by zero in Example(y).
            Judged("HP-32a", "AR-R1: the argument count only classifies the held (Box.Algorithm)(5), so the exported P reuses A and is published once",
                AlgorithmRouteWitness(), "P", "Q");
            Judged("HP-32b", "AR-R2: B(2) then consumes the captured Algorithm member under Q after P was published, admitted (refused at Box.Algorithm until 2026-12-12)",
                AlgorithmRouteWitness(rows: "B(7), A(0), A(1), B(1), B(2)"), "P", "Q");
            Judged("HP-32c", "AR-R5: the argument index reads the argument, not the member, so P reuses A and is published once",
                AlgorithmRouteWitness(args: "Cap(v).Arguments[0]"), "P", "Q");
            Judged("HP-32d", "AR-R7: the loop setup of repeat(v, 0) classifies the step's route and runs no round, so P reuses A",
                AlgorithmRouteWitness(args: "repeat(v, 0)"), "P", "Q");
            Judged("HP-32e", "AR-R6: in the W order the second exported reader P2 = A(0) reuses A after the classification (P and P2 published)",
                AlgorithmRouteWitness(rows: "B(7), A(0), B(1), A(1), B(3)")
                    .Replace("  Q = P[0]\n", "  Q = P[0]\n  P2 = A(0)\n", StringComparison.Ordinal)
                    .Replace("if(k == 2, Q, 7)))", "if(k == 2, Q, if(k == 3, P2, 7))))", StringComparison.Ordinal),
                "P", "Q", "P2");
            Judged("HP-32f", "AR-C1 control: the VALUE v + 0 consumes the member before the exported reader reads A, S[7, L[6], 6, L[6]] (A's reuse was refused, nothing published, until 2026-12-12)",
                AlgorithmRouteWitness(args: "v + 0"), "P", "Q");
            Judged("HP-32g", "AR-D1 control: the direct dot form Box.Algorithm(5) records the member with its member route, S[7, L[6], 1, L[6]] (A's reuse was refused, nothing published, until 2026-12-12)",
                AlgorithmRouteWitness(callee: "Box.Algorithm(5)"), "P", "Q");
            Judged("HP-32h", "Example(y) control: the held (Box.Algorithm)(5) over k / y has one argument at Example(0)",
                AlgorithmRouteExample.Replace("ROWS", "Held.Arguments.count", StringComparison.Ordinal), "Held");
            Judged("HP-32i", "Example(y) control: after the argument count, Held.Invoke() at Example(0) is the division by zero",
                AlgorithmRouteExample.Replace("ROWS", "Held.Arguments.count, Held.Invoke()", StringComparison.Ordinal), "Held");
        }

        // HP-33: THE DUPLICATE NAME RULE OVER THE STRUCTURAL PARENT SEARCH'S PROGRAMS (owner decision 2026-12-10, option
        // A-1; Lean `duplicateNameViolation?`, C# `DuplicatePropertyNames`). The parser refuses a second declaration of a
        // name in one scope; a host-built tree can hold one, and admission refuses the program with `duplicateProperty` for
        // the first repeated name before any row runs. Each case holds such a level where a child looks a name up through
        // it without its body being entered: `Mid`, read through the dot route `Mid.Leaf`, or a pre-wired host level. The
        // lookup takes no part: a VALUE read of the repeated name (HP-33a, HP-33d), an `open` target's head (HP-33b, HP-33e,
        // the dotted HP-33f), a static reference's head in an open target's structure (HP-33c), a read that a nearer
        // declaration of the name answers (HP-33g, HP-33i, HP-33j) and a read of another name the level declares once
        // (HP-33h, HP-33k) are refused alike. So is a static reference's head looked up through a pre-wired host level:
        // R = M (HP-33l) or the member path R = M.N (HP-33m) declared in a host level over one that declares M twice,
        // opened as R or, as the receiver of the dotted target R.N, walked on to M (HP-33o), and with a nearer M declared
        // beside R (HP-33n). (HP-33g…k and HP-33n returned a value — 3, 5, 3, 3, 5 and 3 — while the refusal was the
        // parent search's.)
        {
            static Algorithm.User LibOf(int value) => Namespace(Public("P", Body(N(value))));
            static Algorithm.User OpensReading(Expr target, string name)
                => new(null, L<ParameterPattern>(), L(target), L<Property>(), new OutputBundle([R(name)]));
            static Algorithm.Alias ReferenceTo(string target) => new(null, L<Expr>(), L<Property>(), R(target));
            static Expr MidLeaf(params Property[] members) => Program([], [Prop("Mid", BodyWith(members, N(0)))], Dot(R("Mid"), "Leaf"));
            static Property Ns(string name, string member, int value) => Prop(name, Namespace(Public(member, Body(N(value)))));
            static Property NsPath(int value) => Prop("M", Namespace(Public("N", Namespace(Public("K", Body(N(value)))))));

            Case("HP-33a", "duplicate name, VALUE read through the level: Mid = { D = 1 / D = 2 / Leaf = D / 0 } / Mid.Leaf refuses D (a first selection 1, a last 2)",
                MidLeaf(Prop("D", Body(N(1))), Prop("D", Body(N(2))), Prop("Leaf", Body(R("D")))), "D", "Leaf");
            Case("HP-33b", "duplicate name, an open target's head: Mid = { Lib = { public P = 1 } / Lib = { public P = 2 } / Leaf = { open Lib / P } / 0 } / Mid.Leaf refuses Lib",
                MidLeaf(Prop("Lib", LibOf(1)), Prop("Lib", LibOf(2)), Prop("Leaf", OpensReading(R("Lib"), "P"))), "Lib", "P");
            Case("HP-33c", "duplicate name, a static reference's head in an open target's structure: Mid = { Lib / Lib / A = Lib / Leaf = { open A / P } / 0 } / Mid.Leaf refuses Lib",
                MidLeaf(Prop("Lib", LibOf(1)), Prop("Lib", LibOf(2)), Prop("A", ReferenceTo("Lib")), Prop("Leaf", OpensReading(R("A"), "P"))), "Lib", "P");
            Case("HP-33d", "duplicate name, VALUE read through a pre-wired host level declaring V twice refuses V",
                OpenedThrough(Scope(null, Prop("V", Body(N(1))), Prop("V", Body(N(2)))), [R("V")]), "V");
            Case("HP-33e", "duplicate name, an open target's head M declared twice in a pre-wired host level refuses M",
                Program([OpenBlock(Scope(null, Ns("M", "A", 1), Ns("M", "A", 2)), [R("M")], Public("Run", Body(R("A"))))], [], R("Run")), "A");
            Case("HP-33f", "duplicate name, the head M of the dotted open target M.N declared twice in a pre-wired host level refuses M",
                Program([OpenBlock(Scope(null, NsPath(4), NsPath(5)), [Dot(R("M"), "N")], Public("Run", Body(R("K"))))], [], R("Run")), "K");
            Case("HP-33g", "duplicate name, shadowed: a nearer V answers the read, and the farther level's two Vs refuse V (formerly 3)",
                OpenedThrough(Scope(Scope(null, Prop("V", Body(N(1))), Prop("V", Body(N(2)))), Prop("V", Body(N(3)))), [R("V")]), "V");
            Case("HP-33h", "duplicate name beside the name read: the level declares V once and W twice, and reading V refuses W (formerly 5)",
                OpenedThrough(Scope(null, Prop("W", Body(N(1))), Prop("V", Body(N(5))), Prop("W", Body(N(2)))), [R("V")]), "V", "W");
            Case("HP-33i", "duplicate name, shadowed: a nearer M answers the open target's head, and the farther level's two Ms refuse M (formerly 3)",
                Program([OpenBlock(Scope(Scope(null, Ns("M", "A", 1), Ns("M", "A", 2)), Ns("M", "A", 3)), [R("M")], Public("Run", Body(R("A"))))],
                    [], R("Run")), "A");
            Case("HP-33j", "duplicate name, shadowed: Mid = { D = 1 / D = 2 / Inner = { D = 3 / Leaf = D / 0 } / 0 } / Mid.Inner.Leaf refuses Mid's D (formerly the nearer D, 3)",
                Program([], [Prop("Mid", BodyWith([Prop("D", Body(N(1))), Prop("D", Body(N(2))),
                    Prop("Inner", BodyWith([Prop("D", Body(N(3))), Prop("Leaf", Body(R("D")))], N(0)))], N(0)))],
                    Dot(Dot(R("Mid"), "Inner"), "Leaf")), "D", "Leaf");
            Case("HP-33k", "duplicate name beside the name read: Mid = { E = 1 / E = 2 / D = 5 / Leaf = D / 0 } / Mid.Leaf refuses E (formerly D, 5); Mid's body is never entered",
                MidLeaf(Prop("E", Body(N(1))), Prop("E", Body(N(2))), Prop("D", Body(N(5))), Prop("Leaf", Body(R("D")))), "D", "Leaf");

            static Algorithm.Alias MemberPathTo(string receiver, string member) => new(null, L<Expr>(), L<Property>(), Dot(R(receiver), member));
            static Expr OpenedUnder(ScopeCtx scope, Expr target, string read)
                => Program([OpenBlock(scope, [target], Public("Run", Body(R(read))))], [], R("Run"));
            Case("HP-33l", "duplicate name, a static reference's head through a pre-wired host level: R = M over a level declaring M twice; open R refuses M",
                OpenedUnder(Scope(Scope(null, Ns("M", "A", 1), Ns("M", "A", 2)), Prop("R", ReferenceTo("M"))), R("R"), "A"), "A");
            Case("HP-33m", "duplicate name, the head M of the member-path reference R = M.N through a pre-wired host level declaring M twice refuses M",
                OpenedUnder(Scope(Scope(null, NsPath(4), NsPath(5)), Prop("R", MemberPathTo("M", "N"))), R("R"), "K"), "K");
            Case("HP-33n", "duplicate name, shadowed: an M declared beside the reference R = M answers its head, and the farther level's two Ms refuse M (formerly 3)",
                OpenedUnder(Scope(Scope(null, Ns("M", "A", 1), Ns("M", "A", 2)), Ns("M", "A", 3), Prop("R", ReferenceTo("M"))), R("R"), "A"), "A");
            Case("HP-33o", "duplicate name, the dotted open target R.N whose receiver R = M walks on to M declared twice in a pre-wired host level refuses M",
                OpenedUnder(Scope(Scope(null, NsPath(4), NsPath(5)), Prop("R", ReferenceTo("M"))), Dot(R("R"), "N"), "K"), "K");
        }

        // HP-34: ONE DECLARATION, ONE WRITTEN DECLARATION: AN ALIAS'S TARGET (FWD-03).
        // The source report's SYN witnesses: A = R.m, and the host builds R by copying A (`with`, which keeps A's declaration,
        // so the encoder gives both one `shared` identity) and changing its target to C. Both engines refuse every variant at
        // admission, before evaluation or publication, wherever the copy is declared (a nested level included, HP-34u). With
        // a FRESH R (a newly constructed alias) both admit it. The controls reuse one declaration consistently, run one level
        // in two activations and share spellings and source positions; inline aliases, branch bodies and host-built parent
        // scopes hold occurrences like any level.
        {
            static Algorithm.User Five() => BodyWith([Public("q", Body(N(7)))], N(5));
            static Algorithm.User Holder(Algorithm member, params Property[] more) => BodyWith([Public("m", member), .. more], N(0));
            static Algorithm.User CarrierHolder() => Holder(new Algorithm.Alias(null, L<Expr>(), L<Property>(), R("G")) { IsReference = false },
                Public("G", Namespace(Prop("X", Body(N(1))))));
            static (Algorithm.Alias A, Algorithm.Alias R) Witness(bool fresh)
            {
                var a = new Algorithm.Alias(null, L<Expr>(), L<Property>(), Dot(R("R"), "m"));
                return (a, fresh ? new Algorithm.Alias(null, L<Expr>(), L<Property>(), R("C")) : a with { Target = R("C") });
            }

            static Expr Syn(bool fresh, Algorithm c, params Expr[] rows)
            {
                var (a, r) = Witness(fresh);
                return Program([], [Prop("A", a), Prop("R", r), Prop("C", c)], rows);
            }

            static Expr InF(bool fresh, Expr row)
            {
                var (a, r) = Witness(fresh);
                var body = FnWith(["y"], [Prop("A", a), Prop("R", r), Prop("C", Holder(Five())), Prop("P", Body(R("A")))], row);
                return Program([], [Prop("F", body)], Call("F", N(1)));
            }

            foreach (var (fresh, suffix) in new[] { (false, 0), (true, 1) })
            {
                var kind = fresh ? "SYN_C1: a fresh R" : "SYN_W: R copied from A with a changed target";
                string Id(char letter) => $"HP-34{(char)(letter + suffix)}";
                Case(Id('a'), $"{kind}; the bare read A", Syn(fresh, Holder(Five()), R("A")), "A", "R", "C");
                Case(Id('c'), $"{kind}; the invocation A()", Syn(fresh, Holder(Five()), Call("A")), "A", "R", "C");
                Case(Id('e'), $"{kind}; the member read A.q", Syn(fresh, Holder(Five()), Dot(R("A"), "q")), "A", "R", "C");
                Case(Id('g'), $"{kind}; the arithmetic A + 1", Syn(fresh, Holder(Five()), Add(R("A"), N(1))), "A", "R", "C");
                Case(Id('i'), $"{kind}; a structural carrier at the chase's end, read bare", Syn(fresh, CarrierHolder(), R("A")), "A", "R", "C");
                Case(Id('k'), $"{kind}; a structural carrier at the chase's end, spread [A*]",
                    Syn(fresh, CarrierHolder(), ListOf(new Expr.SequenceSpread(R("A")))), "A", "R", "C");
                cases.Add(new HostParentCase(Id('m'), $"{kind}; publication-sensitive rows A(), C.m over a ticking member",
                    Syn(fresh, Holder(Body(Call("tick"))), Call("A"), Dot(R("C"), "m")), L("A", "R", "C", "m"))
                    { ExpectedTickCount = fresh ? 1 : 0 });
                Case(Id('o'), $"{kind}; inside the activation F(1), attached: a row reads A", InF(fresh, R("A")), "A", "P");
                Case(Id('q'), $"{kind}; inside the activation F(1), detached: the property P = A", InF(fresh, R("P")), "A", "P");
            }

            var reused = new Algorithm.Alias(null, L<Expr>(), L<Property>(), R("C"));
            Case("HP-34s", "control: one alias object held twice in one level is consistent reuse",
                Program([], [Prop("A", reused), Prop("B", reused), Prop("C", Five())], Add(R("A"), R("B"))), "A", "B", "C");
            var copied = new Algorithm.Alias(null, L<Expr>(), L<Property>(), R("C"));
            Case("HP-34t", "control: a copy whose new target is written alike is consistent reuse",
                Program([], [Prop("A", copied), Prop("B", copied with { Target = R("C") }), Prop("C", Five())], Add(R("A"), R("B"))), "A", "B", "C");
            var twoLevels = new Algorithm.Alias(null, L<Expr>(), L<Property>(), R("C"));
            Case("HP-34u", "one declaration with a different target in a nested level is refused wherever it is declared",
                Program([], [Prop("A", twoLevels), Prop("C", Five()), Prop("D", Body(N(9))),
                    Prop("L", BodyWith([Prop("A", twoLevels with { Target = R("D") })], R("A")))], Add(R("A"), R("L"))), "A", "C", "D", "L");
            var activations = new Algorithm.Alias(null, L<Expr>(), L<Property>(), R("C"));
            cases.Add(new HostParentCase("HP-34v", "control: one level in two activations, each its own binding (1 + 1, then 2 + 2)",
                Program([], [Prop("F", FnWith(["y"], [Prop("A", activations), Prop("C", Body(Call("tick")))], Add(R("A"), R("A"))))],
                    Add(Call("F", N(1)), Call("F", N(2)))), L("A", "C")) { ExpectedTickCount = 2 });
            var span = new SourceSpan(new SourcePosition(1, 5), new SourcePosition(1, 6));
            var spanned = new Algorithm.Alias(null, L<Expr>(), L<Property>(), new Expr.Resolve("C") { Span = span });
            Case("HP-34w", "control: two declarations with one target position, and a copy whose target moved only in position",
                Program([], [Prop("A", spanned), Prop("B", new Algorithm.Alias(null, L<Expr>(), L<Property>(), new Expr.Resolve("D") { Span = span })),
                    Prop("E", spanned with { Target = new Expr.Resolve("C") { Span = new SourceSpan(new SourcePosition(7, 1), new SourcePosition(7, 2)) } }),
                    Prop("C", Five()), Prop("D", Body(N(9)))], Add(Add(R("A"), R("B")), R("E"))), "A", "B", "E");
            var inline = new Algorithm.Alias(null, L<Expr>(), L<Property>(), R("C"));
            Case("HP-34x", "inline alias blocks of one level's rows: one declaration, targets C and D, is refused",
                Program([], [Prop("C", Five()), Prop("D", Body(N(9)))], Block(inline), Block(inline with { Target = R("D") })), "C", "D");
            var branch = new Algorithm.Alias(null, L<Expr>(), L<Property>(), R("C"));
            Case("HP-34y", "a clause family's branch bodies: one declaration, targets C and D, is refused",
                Program([], [Prop("C", Five()), Prop("D", Body(N(9))), Prop("K", new Algorithm.Conditional(null, L<Expr>(),
                    L(new CondBranch(new Pattern.LitInt(0), branch), new CondBranch(new Pattern.LitInt(1), branch with { Target = R("D") }))))],
                    Call("K", N(0))), "C", "D");
            var member = new Algorithm.Alias(null, L<Expr>(), L<Property>(), R("C"));
            Case("HP-34z", "a host-built parent scope's members: one declaration, targets C and D, is refused",
                OpenedThrough(Scope(null, Prop("A", member), Prop("B", member with { Target = R("D") }), Prop("C", Five()), Prop("D", Body(N(9)))),
                    [R("A")]), "A", "B");
        }

        // HP-35: A HOST-BUILT RUNTIME-ROW ALIAS WHOSE `.Algorithm` ROUTE SELECTS A DECLARED MEMBER (December 2026). In source,
        // the front end's structural verdict makes `A = Box.Algorithm` over a receiver that declares `Algorithm` the static path
        // it denotes (`AliasTargetRows.IsRuntimeRow`), so the run never decides that step's route. A host-built tree carries no
        // such verdict: the alias chase decides the route member-first at run time (C# `AliasChaseMachine.NavigateRoute` and
        // `IsAlgorithmIntrinsicEdge`; Lean `aliasStepIsRuntime` and `aliasRouteIsIntrinsicWith`), and the declared member makes
        // the step static. So `A` is `Box.Algorithm` for its invocation (HP-35a), its VALUE (HP-35b) and its publication origin
        // (C# `AliasOriginBinding`, Lean `aliasOriginBinding?`): `A()` publishes under Box's `Algorithm`, never under the alias
        // (HP-35c/d). A member-path receiver (HP-35e) and an alias receiver head (HP-35f) are navigated the same way. The access
        // check follows the selection: a local-only member is read inside its activation, attached (HP-35g) and through an
        // exported reader (HP-35h; refused while that reader detached the activation, until owner decision 2026-12-12,
        // option B), and a member declared only in branches is refused (HP-35i). A receiver
        // that declares no `Algorithm` takes the intrinsic route instead (HP-35j). HP-35k/l are rows of HP-35a/d written in
        // ordinary source, where the front end makes the step static. HP-35m reads HP-35d's rows bare first, so the VALUE
        // chase is the first to decide the route; HP-35n is its ordinary-source control.
        // `AlgorithmMemberAliasRouteTests` pins the C# route decisions, and `CoreTests/AliasForwarding.lean` the Lean route
        // and origin of the same shape.
        {
            static Algorithm.Alias Link(Expr receiver) => new(null, L<Expr>(), L<Property>(), Dot(receiver, "Algorithm"));
            static Algorithm.User Declaring(Algorithm member) => BodyWith([Public("Algorithm", member)], N(0));
            static Expr Rooted(Algorithm box, params Expr[] rows) => Program([], [Prop("Box", box), Prop("A", Link(R("Box")))], rows);
            static Expr InF(Expr row)
                => Program([], [Prop("F", FnWith(["y"],
                    [Prop("Box", BodyWith([Local("Algorithm", Body(Add(X("y"), N(0))), "y")], N(0))), Prop("A", Link(R("Box"))), Prop("P", Body(R("A")))],
                    row))], Call("F", N(1)));
            var increment = Fn(["k"], Add(X("k"), N(1)));
            Case("HP-35a", "host-built A = Box.Algorithm over a declared Algorithm(k): the route selects the member, so A(5) is 6",
                Rooted(Declaring(increment), Call("A", N(5))), "A", "Algorithm");
            Case("HP-35b", "host-built A = Box.Algorithm over a declared Algorithm = 7: the VALUE chase's static step reads the member (7)",
                Rooted(Declaring(Body(N(7))), R("A")), "A", "Algorithm");
            cases.Add(new HostParentCase("HP-35c", "host-built A = Box.Algorithm over a ticking Algorithm: A() publishes under Box's Algorithm, not under A",
                Rooted(Declaring(Body(Tick())), Call("A")), L("A", "Algorithm")) { ExpectedTickCount = 1 });
            cases.Add(new HostParentCase("HP-35d", "host-built A = Box.Algorithm: Box.Algorithm and the bare A reuse the entry A() established (1, 1, 1)",
                Rooted(Declaring(Body(Tick())), Call("A"), Dot(R("Box"), "Algorithm"), R("A")), L("A", "Algorithm")) { ExpectedTickCount = 1 });
            Case("HP-35e", "host-built A = Outer.Box.Algorithm: the receiver path is navigated by declared members, so A(5) is 7",
                Program([], [Prop("Outer", BodyWith([Public("Box", Declaring(Fn(["k"], Add(X("k"), N(2)))))], N(0))),
                    Prop("A", Link(Dot(R("Outer"), "Box")))], Call("A", N(5))), "A", "Algorithm");
            Case("HP-35f", "host-built A = B.Algorithm with B = Box: the alias receiver head is read through its structure, so A(5) is 6",
                Program([], [Prop("Box", Declaring(increment)), Prop("B", new Algorithm.Alias(null, L<Expr>(), L<Property>(), R("Box"))),
                    Prop("A", Link(R("B")))], Call("A", N(5))), "A", "B", "Algorithm");
            Case("HP-35g", "inside F(1), A = Box.Algorithm over a local-only Algorithm = y + 0, attached: the selected member is accessible (1)",
                InF(R("A")), "A", "P", "Algorithm");
            Case("HP-35h", "inside F(1), the exported P = A reads A in F(1)'s activation: the route selects the member, admitted, 1 (refused at the member access while P detached F(1), until 2026-12-12)",
                InF(R("P")), "A", "P", "Algorithm");
            Case("HP-35i", "host-built A = Box.Algorithm over a clause family declaring Algorithm only in a branch: refused, never the intrinsic",
                Rooted(new Algorithm.Conditional(null, L<Expr>(),
                    L(new CondBranch(new Pattern.Bind("x"), BodyWith([Prop("Algorithm", Body(N(7)))], N(0))))), R("A")), "A", "Algorithm");
            Case("HP-35j", "control: Box declares no Algorithm, so A = Box.Algorithm takes the intrinsic route over Box's value 5 (type)",
                Rooted(BodyWith([Public("V", Body(N(7)))], N(5)), R("A")), "A", "Box");
            cases.Add(new HostParentCase("HP-35k", "ordinary-source control of HP-35a: the front end makes A = Box.Algorithm a static path (6)",
                Classified("Box = {\n  public Algorithm(k) = k + 1\n}\nA = Box.Algorithm\nA(5)"), L("A", "Algorithm")) { JudgesExposure = true });
            cases.Add(new HostParentCase("HP-35l", "ordinary-source control of HP-35d: A(), Box.Algorithm, A over the static path (1, 1, 1)",
                Classified("Box = {\n  public Algorithm = tick()\n}\nA = Box.Algorithm\nA(), Box.Algorithm, A"), L("A", "Algorithm"))
                { ExpectedTickCount = 1, JudgesExposure = true });
            // HP-35m/n (2026-12-08): HP-35d's rows BARE FIRST. The bare `A` decides the runtime row's route through the VALUE
            // chase and publishes under Box's `Algorithm`; the explicit `A()` that follows is a fresh call (2) that leaves the
            // entry in place, so `Box.Algorithm` reads 1 again: (1, 2, 1) with two ticks and one entry, never one under `A`.
            // HP-35n is the ordinary-source control, over the static path.
            cases.Add(new HostParentCase("HP-35m", "host-built A = Box.Algorithm read bare first: the bare A publishes under Box's Algorithm, A() is fresh (1, 2, 1)",
                Rooted(Declaring(Body(Tick())), R("A"), Call("A"), Dot(R("Box"), "Algorithm")), L("A", "Algorithm")) { ExpectedTickCount = 2 });
            cases.Add(new HostParentCase("HP-35n", "ordinary-source control of HP-35m: A, A(), Box.Algorithm over the static path (1, 2, 1)",
                Classified("Box = {\n  public Algorithm = tick()\n}\nA = Box.Algorithm\nA, A(), Box.Algorithm"), L("A", "Algorithm"))
                { ExpectedTickCount = 2, JudgesExposure = true });
        }

        // HP-36 (FWD-03). A and its copy B hold the same declaration in one level. The cases vary a target's
        // constructor, one of its fields or metadata. HP-36e/f/g/u run both aliases and return 5 + 5.
        // Every other case puts E(x) with no output before the pair. A conflicting pair produces illegalInEval
        // before the walk reaches E. An agreeing pair reaches E and produces explicitParamsRequireOutput.
        // This distinguishes admission verdicts in the shared observation, which carries the error category.
        {
            static Algorithm.User Five() => BodyWith([Public("q", Body(N(7)))], N(5));
            static Algorithm.User Holder() => BodyWith([Public("m", Five())], N(0));
            static Expr Pair(Expr first, Expr second, params Expr[] rows)
            {
                var a = new Algorithm.Alias(null, L<Expr>(), L<Property>(), first);
                Property[] level = [Prop("A", a), Prop("B", a with { Target = second }), Prop("R", Holder()), Prop("S", Holder()),
                    Prop("X", Body(N(3))), Prop("Y", Body(N(4)))];
                // Without requested alias reads, the first walk violation comes from E(x) with no output.
                return rows.Length == 0
                    ? Program([], [Prop("E", Fn(["x"]) with { HasExplicitParameterList = true }), .. level], N(0))
                    : Program([], level, rows);
            }

            static Expr Both() => Add(R("A"), R("B"));
            static Expr Index(Expr target, params Expr[] selectors) => new Expr.Index(target, new OutputBundle(selectors));
            static Expr Compare(Expr first, ComparisonOp op, Expr operand) => new Expr.Comparison(first, L(new ComparisonLink(op, operand)));
            static SourceSpan At(int line) => new(new SourcePosition(line, 1), new SourcePosition(line, 2));
            static Expr Compound(int line) => ListOf(
                Call(new Expr.Resolve("F") { Span = At(line) }, new Expr.Num(1) { Span = At(line) }),
                Index(R("X"), N(0)) with { Span = At(line) },
                new Expr.Unary(UnaryOp.Minus, R("Y")) { Span = At(line) },
                new Expr.Capture(new OutputBundle([N(1), Str("two")])),
                Compare(R("X"), ComparisonOp.Le, R("Y")),
                new Expr.EmptySequence(1),
                new Expr.BoolLiteral(true),
                Add(X("x"), N(1)),
                new Expr.SequenceConstruct(R("X"), R("Y")),
                Block(new Algorithm.Builtin(BuiltinId.tick)),
                new Expr.SequenceSpread(R("X")) { SpreadMarkerSpan = At(line) });

            var fallbackSpan = new SourceSpan(new SourcePosition(4, 3), new SourcePosition(4, 4));
            Case("HP-36a", "dot edge member name: A = R.m, its copy B = R.n is another target (refused)",
                Pair(Dot(R("R"), "m"), Dot(R("R"), "n")), "A", "B");
            Case("HP-36b", "dot edge target: A = R.m, its copy B = S.m is another target (refused)",
                Pair(Dot(R("R"), "m"), Dot(R("S"), "m")), "A", "B");
            Case("HP-36c", "dot edge fallback: A = R.m, its copy B = R.m with the parameter fallback m is another target (refused)",
                Pair(Dot(R("R"), "m"), new Expr.DotCall(R("R"), "m") { LexicalFallback = X("m") }), "A", "B");
            Case("HP-36d", "dot edge argument bundle: A = R.m, its copy B = R.m() is another target (refused)",
                Pair(Dot(R("R"), "m"), new Expr.DotCall(R("R"), "m", OutputBundle.Empty)), "A", "B");
            Case("HP-36e", "control: the copy's R.m differs only in spans, member span and an explicit default fallback (5 + 5)",
                Pair(Dot(R("R"), "m"), new Expr.DotCall(new Expr.Resolve("R") { Span = At(2) }, "m")
                    { Span = At(3), MemberSpan = fallbackSpan, LexicalFallback = new Expr.Resolve("m") { Span = fallbackSpan } }, Both()),
                "A", "B", "R");
            var holder = Holder();
            Case("HP-36f", "control: both targets read m of ONE block object (5 + 5)",
                Pair(Dot(Block(holder), "m"), Dot(Block(holder), "m"), Both()), "A", "B");
            var copied = Holder();
            Case("HP-36g", "control: the copy's target reads m of a `with` copy of the block, one declaration (5 + 5)",
                Pair(Dot(Block(copied), "m"), Dot(Block(copied with { }), "m"), Both()), "A", "B");
            Case("HP-36h", "a block is its declaration: the copy's target reads m of an equal block built anew (refused)",
                Pair(Dot(Block(Holder()), "m"), Dot(Block(Holder()), "m")), "A", "B");
            Case("HP-36i", "call arguments: F(1) and F(2) (refused)", Pair(Call("F", N(1)), Call("F", N(2))), "A", "B");
            Case("HP-36j", "index selectors: X[0] and X[1] (refused)", Pair(Index(R("X"), N(0)), Index(R("X"), N(1))), "A", "B");
            Case("HP-36k", "list kinds: [1, 2] and the capture (1, 2) (refused)",
                Pair(ListOf(N(1), N(2)), new Expr.Capture(new OutputBundle([N(1), N(2)]))), "A", "B");
            Case("HP-36l", "unary operand: -X and -Y (refused)",
                Pair(new Expr.Unary(UnaryOp.Minus, R("X")), new Expr.Unary(UnaryOp.Minus, R("Y"))), "A", "B");
            Case("HP-36m", "binary operator: X + Y and X - Y (refused)", Pair(Add(R("X"), R("Y")), Sub(R("X"), R("Y"))), "A", "B");
            Case("HP-36n", "comparison operator: X < Y and X <= Y (refused)",
                Pair(Compare(R("X"), ComparisonOp.Lt, R("Y")), Compare(R("X"), ComparisonOp.Le, R("Y"))), "A", "B");
            Case("HP-36o", "name kinds: the name X and the parameter reference X (refused)", Pair(R("X"), X("X")), "A", "B");
            Case("HP-36p", "literal kinds: 1 and true (refused)", Pair(N(1), new Expr.BoolLiteral(true)), "A", "B");
            Case("HP-36q", "string values: \"a\" and \"b\" (refused)", Pair(Str("a"), Str("b")), "A", "B");
            Case("HP-36r", "empty sequence depth: () and (()) (refused)", Pair(new Expr.EmptySequence(0), new Expr.EmptySequence(1)), "A", "B");
            Case("HP-36s", "spread: X* and X (refused)", Pair(new Expr.SequenceSpread(R("X")), R("X")), "A", "B");
            // Zero ticks: the two targets are one written target, so admission goes on to the semantic validation walk,
            // which refuses E(x) with no output (explicitParamsRequireOutput) before anything evaluates. The tick builtin is
            // only an item of the targets' lists and is never invoked, and no row reads A or B (ownership-and-lookup.md
            // § Callable aliases and bare forwarding, FWD-03; evaluator-and-hosting.md § The `tick()` diagnostic counter:
            // only the invocation `tick()` executes it).
            Ticking(0, "HP-36t", "control: a compound target of every other constructor rebuilt with other spans is one written target (E is reported)",
                Pair(Compound(5), Compound(9)), "A", "B");
            // A number in the dot fallback of a STATIC target (owner decision of 2026-12-08,
            // option 2, compares its stored representation). Lean's Int literal has one representation per value, so the
            // encoder prints these only in the representation their digits parse to; the other representations
            // (1.0, 1e3, -0, NaN payloads) are C#-only rows of AliasDeclarationConflictAdmissionTests.
            static Expr MemberOr(int fallback) => new Expr.DotCall(R("R"), "m") { LexicalFallback = N(fallback) };
            Case("HP-36u", "control: a number in a static target, A = R.m with the literal fallback 1, its copy's fallback a rebuilt 1 (5 + 5)",
                Pair(MemberOr(1), MemberOr(1), Both()), "A", "B");
            Case("HP-36v", "a number in a static target: the literal fallbacks 1 and 2 are two targets (refused)",
                Pair(MemberOr(1), MemberOr(2)), "A", "B");
        }

        // HP-37 (FWD-03): ONE DECLARATION, ONE WRITTEN DECLARATION: AN ALIAS'S KIND, OPENS AND OWN DECLARATIONS. Two
        // aliases of one declaration with ONE written target G must also agree on their kind, their own opens and their own
        // declarations. The host copies A (`with`, which keeps its declaration, so the encoder gives both one `shared`
        // identity) and changes one of them: the copy is refused at admission in both engines, before evaluation or
        // publication, wherever it is declared (a nested level included, HP-37n). A fresh alias (a newly constructed one)
        // runs and shows what the part decides: where B.X looks for X (G's members or the carrier's own), which G a
        // lookup-relevant open names, and which member a carrier exposes. The controls are unchanged and structurally
        // equivalent copies, whose member X is one declaration cached once, and a copy differing only in source positions.
        {
            static Algorithm.User GWith(int v) => BodyWith([Public("X", Body(N(v)))], N(0));
            static Algorithm.User Library(int v) => BodyWith([Public("G", GWith(v))], N(0));
            static Algorithm.Alias Reference(params Expr[] opens) => new(null, L(opens), L<Property>(), R("G"));
            static Algorithm.Alias Carrier(params Property[] members) => new(null, L<Expr>(), L(members), R("G")) { IsReference = false };
            static Expr[] ReadsX(params Expr[] before) => [.. before, Dot(R("A"), "X"), Dot(R("B"), "X")];
            static Expr KindLevel(Algorithm a, Algorithm b, params Expr[] before)
                => Program([], [Prop("G", GWith(1)), Prop("A", a), Prop("B", b)], ReadsX(before));
            static Expr OpenLevel(Algorithm a, Algorithm b)
                => Program([], [Prop("L1", Library(1)), Prop("L2", Library(2)), Prop("A", a), Prop("B", b)], ReadsX());

            var kind = Reference();
            Case("HP-37a", "kind: A = G, its copy B switched into a structural carrier: B.X would read B's own X (refused)",
                KindLevel(kind, kind with { IsReference = false }), "A", "B");
            var carrierFirst = Carrier();
            Case("HP-37b", "kind: a carrier A = { G }, its copy B switched into a transparent reference (refused)",
                KindLevel(carrierFirst, carrierFirst with { IsReference = true }), "A", "B");
            Case("HP-37c", "control: a fresh carrier B = { G } reads X among its own declarations, and it has none",
                KindLevel(Reference(), Carrier()), "A", "B");
            Case("HP-37d", "control: a fresh carrier B = { public X = 2; G } reads its own X (1, 2)",
                KindLevel(Reference(), Carrier(Public("X", Body(N(2))))), "A", "B");
            var unchanged = Reference();
            Case("HP-37e", "control: an unchanged copy of A = G (1, 1)", KindLevel(unchanged, unchanged with { }), "A", "B");
            var opened = Reference(R("L1"));
            Case("HP-37f", "opens: A = G opening L1, its copy B opening L2 instead (refused)",
                OpenLevel(opened, opened with { Opens = L(R("L2")) }), "A", "B");
            Case("HP-37g", "control: a fresh B = G opening L2 names L2's G (1, 2)",
                OpenLevel(Reference(R("L1")), Reference(R("L2"))), "A", "B");
            var rebuilt = Reference(R("L1"));
            Case("HP-37h", "control: the copy's open list rebuilt alike (1, 1)", OpenLevel(rebuilt, rebuilt with { Opens = L(R("L1")) }), "A", "B");
            var member = Carrier(Public("X", Body(N(1))));
            Case("HP-37i", "declarations: a carrier exposing X = 1, its copy exposing a new X = 2 (refused)",
                KindLevel(member, member with { Properties = L(Public("X", Body(N(2)))) }), "A", "B");
            Case("HP-37j", "declarations: the copy keeps the member's algorithm but makes it private (refused)",
                KindLevel(member, member with { Properties = L(member.Properties[0] with { IsPublic = false }) }), "A", "B");
            Case("HP-37k", "control: a fresh carrier exposing X = 2 (1, 2)",
                KindLevel(Carrier(Public("X", Body(N(1)))), Carrier(Public("X", Body(N(2))))), "A", "B");
            var copiedMember = Carrier(Public("X", Body(N(1))));
            Case("HP-37l", "control: the copy's member is a record copy over a `with` copy of its algorithm, one declaration (1, 1)",
                KindLevel(copiedMember, copiedMember with
                {
                    Properties = L(copiedMember.Properties[0] with { Value = (Algorithm.User)copiedMember.Properties[0].Value with { } }),
                }), "A", "B");
            var span = new SourceSpan(new SourcePosition(4, 1), new SourcePosition(4, 2));
            var located = Carrier(Public("X", Body(N(1)))) with { Opens = L(R("L1")) };
            Case("HP-37m", "control: the copy differs only in the positions of its target, open and member (1, 1)",
                Program([], [Prop("G", GWith(1)), Prop("L1", Library(1)), Prop("A", located), Prop("B", located with
                {
                    Target = new Expr.Resolve("G") { Span = span },
                    Opens = L<Expr>(new Expr.Resolve("L1") { Span = span }),
                    Properties = L(located.Properties[0] with { DeclarationSpans = L(span) }),
                })], ReadsX()), "A", "B");
            var nested = Reference();
            Case("HP-37n", "kind: the carrier copy in a nested level is refused wherever it is declared",
                Program([], [Prop("G", GWith(1)), Prop("A", nested), Prop("L", BodyWith(
                    [Prop("G", GWith(1)), Prop("B", nested with { IsReference = false, Properties = L(Public("X", Body(N(2)))) })],
                    Dot(R("B"), "X")))], Dot(R("A"), "X"), R("L")), "A", "L");
            var walk = Reference();
            Case("HP-37o", "an earlier E(x) with no output: the field conflict is reported before the walk (refused)",
                Program([], [Prop("E", Fn(["x"]) with { HasExplicitParameterList = true }), Prop("G", GWith(1)), Prop("A", walk),
                    Prop("B", walk with { IsReference = false })], ReadsX()), "A", "B");
            var both = Reference();
            Case("HP-37p", "a copy that changes its target to H and its kind reports the target first (refused)",
                Program([], [Prop("G", GWith(1)), Prop("H", GWith(2)), Prop("A", both),
                    Prop("B", both with { IsReference = false, Target = R("H") })], ReadsX()), "A", "B");
            var ticking = Reference();
            cases.Add(new HostParentCase("HP-37q", "a tick before the kind copy's reads: refused before anything runs or is published",
                KindLevel(ticking, ticking with { IsReference = false }, Tick()), L("A", "B")) { ExpectedTickCount = 0 });
        }

        // HP-38: COPIES OF ONE DECLARATION UNDER THE OPEN WALK (C# `Evaluator.OpenStructureKey`; Lean's `openStructure`
        // keeps no key). One declaration is one written declaration, compared whole wherever its copies stand. A copy whose
        // own-declaration list is rebuilt around the same member (HP-38c) or whose opens list is rebuilt alike (HP-38d, and
        // HP-38h with no own declarations) is the same declaration and the same declaring scope, so the open of both opens ONE
        // provider and reads X once; each opened alone reads the same cached X (HP-38i/j). A copy of the block U that declares
        // another N is a second written declaration of U's identity: the program is refused before evaluation whether the
        // copy stands in an alias's written target (HP-38a, and each alias opened alone, HP-38e) or among its own
        // declarations (HP-38b); a copy that also writes an output row is reported for its own declarations, which rank
        // before the rows (HP-38k). The controls: one object under two names is one provider (HP-38f), a rebuilt target is
        // one provider (HP-38g), and a genuinely distinct body needs a fresh declaration of the block AND of the alias
        // (HP-38l: 1, 2), since an alias copy whose member is another declaration differs in its own declarations: HP-38m
        // rebuilds HP-38c's list around H = a holder constructed anew, the same contents under another declaration, and is
        // refused.
        {
            static Algorithm.User Lib(int value) => Namespace(Public("X", Body(N(value))));
            static Algorithm.User Holder(int value) => Namespace(Public("N", Lib(value)));
            static Algorithm.User ChangedCopy(Algorithm.User holder, int value) => holder with { Properties = L(Public("N", Lib(value))) };
            static Expr OpensBoth(Algorithm a, Algorithm b, params Property[] more)
                => Program([R("A"), R("B")], [Prop("A", a), Prop("B", b), .. more], R("X"));

            var u = Holder(1);
            var inTarget = new Algorithm.Alias(null, L<Expr>(), L<Property>(), Dot(Block(u), "N"));
            var inTargetCopy = inTarget with { Target = Dot(Block(ChangedCopy(u, 2)), "N") };
            Case("HP-38a", "A = { U }.N and its copy B = { U' }.N, U' a copy of U declaring another N: refused before evaluation",
                OpensBoth(inTarget, inTargetCopy), "A", "B");

            var own = Holder(1);
            var ownDeclared = new Algorithm.Alias(null, L<Expr>(), L(Prop("H", own)), Dot(R("H"), "N"));
            Case("HP-38b", "A = H.N with its own H = U and its copy B with its own H = U', a copy of U declaring another N: refused before evaluation",
                OpensBoth(ownDeclared, ownDeclared with { Properties = L(Prop("H", ChangedCopy(own, 2))) }), "A", "B");

            var shared = Holder(1);
            var listed = new Algorithm.Alias(null, L<Expr>(), L(Prop("H", shared)), Dot(R("H"), "N"));
            var listedCopy = listed with { Properties = L(Prop("H", shared)) };
            Case("HP-38c", "A = H.N with its own H = U and its copy B with a rebuilt list holding the same U: open A, B is one provider (1)",
                OpensBoth(listed, listedCopy), "A", "B");

            var opening = new Algorithm.Alias(null, L(R("Lib")), L(Prop("H", Holder(1))), Dot(R("H"), "N"));
            var openingCopy = opening with { Opens = L(R("Lib")) };
            Case("HP-38d", "A = H.N with its own H = U and its own open Lib, its copy B with the opens list rebuilt alike: open A, B is one provider (1)",
                OpensBoth(opening, openingCopy, Prop("Lib", Lib(9))), "A", "B");

            static Algorithm.User OpensAndReads(string opened) => new(null, L<ParameterPattern>(), L(R(opened)), L<Property>(), new OutputBundle([R("X")]));
            Case("HP-38e", "HP-38a with each alias opened alone by its own reader: refused before evaluation",
                Program([], [Prop("A", inTarget), Prop("B", inTargetCopy), Prop("Ra", OpensAndReads("A")), Prop("Rb", OpensAndReads("B"))],
                    R("Ra"), R("Rb")), "Ra", "Rb");

            var once = new Algorithm.Alias(null, L(R("Lib")), L(Prop("H", Holder(1))), Dot(R("H"), "N"));
            Case("HP-38f", "control: one object A = H.N held as both A and B is one provider (1)",
                OpensBoth(once, once, Prop("Lib", Lib(9))), "A", "B");

            var named = new Algorithm.Alias(null, L<Expr>(), L<Property>(), R("Lib"));
            Case("HP-38g", "control: A = Lib and its copy B with a rebuilt target Lib are one provider (7)",
                OpensBoth(named, named with { Target = R("Lib") }, Prop("Lib", Lib(7))), "A", "B");

            var plain = new Algorithm.Alias(null, L(R("Lib")), L<Property>(), R("Lib"));
            Case("HP-38h", "control: A = Lib opening Lib, no own declarations, and its copy B with the opens list rebuilt alike are one provider (7)",
                OpensBoth(plain, plain with { Opens = L(R("Lib")) }, Prop("Lib", Lib(7))), "A", "B");

            // Each alias opened alone by its own reader Ra or Rb, the shape of HP-38e.
            static Expr ReadsEachAlone(Algorithm a, Algorithm b, params Property[] more)
                => Program([], [Prop("A", a), Prop("B", b), .. more, Prop("Ra", OpensAndReads("A")), Prop("Rb", OpensAndReads("B"))],
                    R("Ra"), R("Rb"));
            Case("HP-38i", "control: each alias of HP-38c opened alone reads X = 1, one declaration cached once (1, 1)",
                ReadsEachAlone(listed, listedCopy), "Ra", "Rb");
            Case("HP-38j", "control: each alias of HP-38d opened alone reads X = 1, one declaration cached once (1, 1)",
                ReadsEachAlone(opening, openingCopy, Prop("Lib", Lib(9))), "Ra", "Rb");
            var rowAdded = inTarget with { Target = Dot(Block(ChangedCopy(u, 2) with { Output = new OutputBundle([N(0)]) }), "N") };
            Case("HP-38k", "HP-38e with U' also writing the row 0 under U's declaration is refused for its own declarations, compared before its rows",
                ReadsEachAlone(inTarget, rowAdded), "Ra", "Rb");
            var freshBody = new Algorithm.User(null, L<ParameterPattern>(), L<Expr>(), L(Public("N", Lib(2))), new OutputBundle([N(0)]));
            Case("HP-38l", "control: HP-38k's block and alias constructed anew are fresh declarations with distinct bodies (1, 2)",
                ReadsEachAlone(inTarget, new Algorithm.Alias(null, L<Expr>(), L<Property>(), Dot(Block(freshBody), "N"))), "Ra", "Rb");
            Case("HP-38m", "HP-38c's copy with its list rebuilt around H = a holder constructed anew is refused for its own declarations",
                OpensBoth(listed, listed with { Properties = L(Prop("H", Holder(1))) }), "A", "B");
        }

        // HP-39: OPTION K'S WORKSHEET AND ITS TWO CONTROLS (Option K recorded 2026-12-06: static exposure does not follow a
        // returned callable; replaced by owner decision 2026-12-12, option B: an exported calculation inherits nothing from
        // its reader). The worksheet is the portable case `exported-property-reads-through-callable-of-its-own-call`, whose
        // generated guards check its value and publication; its two probes run in the source runner only, so these rows
        // make them durable Lean checks. Each program keeps the worksheet's common prefix through `B = F(1).Algorithm`
        // (OptionKWorksheetPrefix). HP-39a is the case's own row B(1): P's evaluation inherits nothing from B(1), and its
        // B(0) returns into F(1) and reads the captured y = 1 (until option B P detached F(1) and that read was refused with
        // unknownName before P published). HP-39b replaces only that row with F.P, read outside every call; HP-39c adds
        // C = F(2).Algorithm and the row C(1), which demands P inside the other invocation F(2). All three give raw 1, one
        // value, P published once. The trees are the front end's own classification (P exported, G local-only on y),
        // judged by Lean's exposure judgment, and P is watched.
        {
            void Judged(string id, string description, string rows)
                => cases.Add(new(id, description, Classified(OptionKWorksheet(rows)), L("P")) { JudgesExposure = true });
            Judged("HP-39a", "Option K worksheet B(1): P's B(0) reads y in F(1), 1 (refused with unknownName before P published while P detached F(1), until 2026-12-12)",
                "B(1)");
            Judged("HP-39b", "Option K control: the row F.P reads P outside every call, so B(0) reads the captured y = 1 (1)",
                "F.P");
            Judged("HP-39c", "Option K control: C = F(2).Algorithm and the row C(1) demand P inside F(2), and B(0) reads F(1)'s captured y (1)",
                "C = F(2).Algorithm\nC(1)");
        }

        // HP-40: THE DUPLICATE NAME RULE OVER THE DIRECT MEMBER SELECTION'S PROGRAMS (owner decision 2026-12-10, option
        // A-1; Lean `duplicateNameViolation?`, C# `DuplicatePropertyNames`). A dot edge selects a member of a receiver whose
        // body is never entered: the host-built `Mid` of `Mid.D`, read through its structure. When `Mid` declares a name
        // twice, both engines refuse the program at admission with `duplicateProperty` for it, in either declaration order
        // (HP-40a, HP-40b), whatever the program does with `Mid`: a member call (HP-40c), a callee (HP-40d), a receiver
        // navigated on (HP-40e), under an alias receiver (HP-40f), as an alias's target (HP-40g), under a parameter receiver
        // (HP-40h), spelled like an intrinsic (HP-40i `string`, HP-40j `Algorithm`), with declarations that would each fail
        // with their own error (HP-40k), beside a lexical extension `D(r)` (HP-40l), reading a unique `E` beside two `D`s
        // (HP-40n) or a unique `D` beside two `E`s (HP-40o), missing beside two `E`s where the extension would answer
        // (HP-40p), and never demanding the selection (HP-40q). The control declares `D` once and selects it (HP-40m).
        // (HP-40n…q returned a value — 5, 5, 999 and 5 — while the refusal was the member selection's.)
        {
            static Property Const(string name, int value) => Prop(name, Body(N(value)));
            static Property Inc(string name, int delta) => Prop(name, Fn(["x"], Add(X("x"), N(delta))));
            static Property Holder(string name, int value) => Prop(name, BodyWith([Const("X", value)], N(0)));
            static Expr MidD() => Dot(R("Mid"), "D");
            static Expr MidWith(Property[] mid, Property[] more, params Expr[] rows)
                => Program([], [Prop("Mid", BodyWith(mid, N(0))), .. more], rows);
            Property[] twoDs = [Const("D", 1), Const("D", 2)];
            var extension = Prop("D", Fn(["r"], N(999)));

            Case("HP-40a", "duplicate member name, VALUE read: Mid = { D = 1 / D = 2 / 0 } / Mid.D refuses D (a first selection 1, a last 2)",
                MidWith(twoDs, [], MidD()), "D");
            Case("HP-40b", "duplicate member name in the other order: Mid = { D = 2 / D = 1 / 0 } / Mid.D refuses D",
                MidWith([Const("D", 2), Const("D", 1)], [], MidD()), "D");
            Case("HP-40c", "duplicate member name, member call: Mid = { D(x) = x + 10 / D(x) = x + 20 / 0 } / Mid.D(3) refuses D (13 or 23)",
                MidWith([Inc("D", 10), Inc("D", 20)], [], new Expr.DotCall(R("Mid"), "D", new OutputBundle([N(3)]))), "D");
            Case("HP-40d", "duplicate member name, callee: (Mid.D)(3) over two D(x) refuses D (13 or 23)",
                MidWith([Inc("D", 10), Inc("D", 20)], [], Call(MidD(), N(3))), "D");
            Case("HP-40e", "duplicate member name, a receiver navigated on: Mid = { D = { X = 1 } / D = { X = 2 } / 0 } / Mid.D.X refuses D",
                MidWith([Holder("D", 1), Holder("D", 2)], [], Dot(MidD(), "X")), "D", "X");
            Case("HP-40f", "duplicate member name under an alias receiver: A = Mid / A.D refuses D",
                MidWith(twoDs, [Prop("A", new Algorithm.Alias(null, L<Expr>(), L<Property>(), R("Mid")))], Dot(R("A"), "D")), "A", "D");
            Case("HP-40g", "duplicate member name, an alias's target: A = Mid.D / A refuses D",
                MidWith(twoDs, [Prop("A", new Algorithm.Alias(null, L<Expr>(), L<Property>(), MidD()))], R("A")), "A", "D");
            Case("HP-40h", "duplicate member name under a parameter receiver: G(m) = m.D / G(Mid) refuses D",
                MidWith(twoDs, [Prop("G", Fn(["m"], Dot(X("m"), "D")))], Call("G", R("Mid"))), "D");
            Case("HP-40i", "duplicate member name spelled string: Mid = { string = 1 / string = 2 / 0 } / Mid.string refuses string",
                MidWith([Const("string", 1), Const("string", 2)], [], Dot(R("Mid"), "string")), "string");
            Case("HP-40j", "duplicate member name spelled Algorithm: Mid = { Algorithm = 1 / Algorithm = 2 / 0 } / Mid.Algorithm refuses Algorithm",
                MidWith([Const("Algorithm", 1), Const("Algorithm", 2)], [], Dot(R("Mid"), "Algorithm")), "Algorithm");
            Case("HP-40k", "duplicate member name, neither declaration runs: Mid = { D = 1 / 0 / D = Nope / 0 } / Mid.D refuses D (div0 or unknownName)",
                MidWith([Prop("D", Body(Div(N(1), N(0)))), Prop("D", Body(R("Nope")))], [], MidD()), "D");
            Case("HP-40l", "duplicate member name beside an extension: D(r) = 999 beside Mid = { D = 1 / D = 2 / 0 } / Mid.D refuses D",
                MidWith(twoDs, [extension], MidD()), "D");
            Case("HP-40m", "duplicate member name control: one declaration, Mid = { D = 1 / 0 } / Mid.D selects it (1)",
                MidWith([Const("D", 1)], [], MidD()), "D");
            Case("HP-40n", "duplicate member name beside the member read: a unique E beside two Ds, Mid = { D = 1 / D = 2 / E = 5 / 0 } / Mid.E refuses D (formerly 5)",
                MidWith([.. twoDs, Const("E", 5)], [], Dot(R("Mid"), "E")), "D", "E");
            Case("HP-40o", "duplicate member name beside the member read: a unique D beside two Es, Mid = { E = 1 / E = 2 / D = 5 / 0 } / Mid.D refuses E (formerly 5); Mid's body is never entered",
                MidWith([Const("E", 1), Const("E", 2), Const("D", 5)], [], MidD()), "D", "E");
            Case("HP-40p", "duplicate member name beside a miss: Mid.D over two Es, with the extension D(r) = 999, refuses E (formerly 999)",
                MidWith([Const("E", 1), Const("E", 2)], [extension], MidD()), "E");
            Case("HP-40q", "duplicate member name, never demanded: F(a, b) = b / F(Mid.D, 5) over two Ds refuses D (formerly 5)",
                MidWith(twoDs, [Prop("F", Fn(["a", "b"], X("b")))], Call("F", MidD(), N(5))), "D");
        }

        // HP-41: A DUPLICATE NAME BEFORE A MISSING OUTPUT (owner decision 2026-12-10, option A-1; Lean
        // `duplicateNameViolation?`, C# `DuplicatePropertyNames`). Only a host-built body can both declare a name twice
        // and have no written output: the parser refuses a second declaration of a name in one scope. Every case uses ONE
        // such body object, `{ D = 1 / D = 2 }` with no written output. The duplicate name is admission's, checked before
        // any reader enters the body, and the missing output is a reader's, so both engines refuse the program with
        // `duplicateProperty` for `D` whichever reader the program names: the property read `Mid` (HP-41a), the program's
        // anonymous row (HP-41b) and the explicit call `Mid()` (HP-41c), whose driver checks the callee's written output
        // before the body is entered (Lean `EvalBody.evalNeedUserSupplyOutput`, C# `Evaluator.EvalNeedUserSupplyCounted`)
        // and reported `missingOutput` while the duplicate was refused at body entry. No case looks a name up through
        // `Mid` (HP-33) or selects a member of it (HP-40).
        {
            var duplicateWithoutOutput = Namespace(Prop("D", Body(N(1))), Prop("D", Body(N(2))));
            Case("HP-41a", "duplicate name before a missing output, property read: Mid = { D = 1 / D = 2 } with no output / Mid refuses D",
                Program([], [Prop("Mid", duplicateWithoutOutput)], R("Mid")), "Mid", "D");
            Case("HP-41b", "duplicate name before a missing output, anonymous row: the same body { D = 1 / D = 2 } with no output as the program's row refuses D",
                Program([], [], Block(duplicateWithoutOutput)), "D");
            Case("HP-41c", "duplicate name before a missing output, explicit call: Mid() over the same body refuses D (formerly missingOutput)",
                Program([], [Prop("Mid", duplicateWithoutOutput)], Call("Mid")), "Mid", "D");
        }

        // HP-42: ONE DECLARATION, ONE WRITTEN DECLARATION: A STANDALONE ALGORITHM (RUN-07(e); Lean `declarationConflict?`,
        // C# `WrittenDeclarations`). A `with` copy keeps its declaration, so a copy that changes anything written is refused
        // before evaluation in both engines: its own open targets (HP-42a), its output rows (HP-42b), its parameters
        // (HP-42c), a clause family's branches (HP-42d), its own declarations (HP-42h) or the scope a block it writes is
        // pre-wired under (HP-42j, HP-42k). Constructing the copy anew gives (10, 20) (HP-42e). Controls that keep the
        // written declaration: one object read twice and an unchanged copy (HP-42f), a copy under another pre-wired host
        // parent, opened (the route that keeps a pre-wired parent) by its own reader (HP-42g), one body object declared
        // under two owners, which the evaluator wires to each, so one declaration returns two results (HP-42i), a record
        // copy of an opened block under the same host parent object (HP-42l), and one member record held by copies of two
        // declarations (HP-42m): an occurrence's own wiring is no part of what is written.
        {
            static Algorithm.User Lib(int value) => Namespace(Public("X", Body(N(value))));
            var viewL = new Algorithm.User(null, L<ParameterPattern>(), L(R("L")), L<Property>(), new OutputBundle([R("X")]));
            Case("HP-42a", "own opens: G opens L and its copy H opens R keeping G's declaration are refused before evaluation",
                Program([], [Prop("L", Lib(10)), Prop("R", Lib(20)), Prop("G", viewL), Prop("H", viewL with { Opens = L(R("R")) })], R("G"), R("H")),
                "G", "H", "X");

            var ten = Body(N(10));
            Case("HP-42b", "output rows: A = 10 and its copy B = 20 keeping A's declaration are refused before evaluation",
                Program([], [Prop("A", ten), Prop("B", ten with { Output = new OutputBundle([N(20)]) })], R("A"), R("B")), "A", "B");
            var identity = Fn(["x"], X("x"));
            Case("HP-42c", "parameters: F(x) = x and its copy G(y) = x keeping F's declaration are refused before evaluation",
                Program([], [Prop("F", identity), Prop("G", identity with { ParameterPatterns = L<ParameterPattern>(new CaptureParameterPattern("y")) })],
                    Call("F", N(1)), Call("G", N(1))), "F", "G");
            var family = new Algorithm.Conditional(null, L<Expr>(), L(new CondBranch(new Pattern.LitInt(0), Body(N(10))), new CondBranch(new Pattern.Bind("x"), Body(N(20)))));
            Case("HP-42d", "branches: a clause family and its copy with another branch list keeping its declaration are refused before evaluation",
                Program([], [Prop("F", family), Prop("G", family with { Branches = L(new CondBranch(new Pattern.Bind("x"), Body(N(30)))) })],
                    Call("F", N(0)), Call("G", N(0))), "F", "G");
            Case("HP-42e", "control: A = 10 and B = 20 constructed anew are two declarations: A, B is (10, 20)",
                Program([], [Prop("A", ten), Prop("B", Body(N(20)))], R("A"), R("B")), "A", "B");

            Case("HP-42f", "control: A = 10 held as A and B, and an unchanged copy C, are one declaration: (10, 10, 10)",
                Program([], [Prop("A", ten), Prop("B", ten), Prop("C", ten with { })], R("A"), R("B"), R("C")), "A", "B", "C");
            var opened = new Algorithm.User(Scope(null, Prop("V", Body(N(10)))), L<ParameterPattern>(), L<Expr>(), L(Public("Run", Body(R("V")))), OutputBundle.Empty);
            var reopened = opened with { Parent = Scope(null, Prop("V", Body(N(20)))) };
            static Algorithm.User OpensAndRuns(Algorithm.User block) => new(null, L<ParameterPattern>(), L(Block(block)), L<Property>(), new OutputBundle([R("Run")]));
            Case("HP-42g", "control: an opened block under a pre-wired host parent with V = 10 and its copy under one with V = 20 are one declaration under two parents: Ra, Rb is (10, 20)",
                Program([], [Prop("Ra", OpensAndRuns(opened)), Prop("Rb", OpensAndRuns(reopened))], R("Ra"), R("Rb")), "Ra", "Rb", "Run", "V");
            var own = BodyWith([Prop("P", Body(N(1)))], R("P"));
            Case("HP-42h", "own declarations: A = P with its own P = 1 and its copy with its own P = 2 keeping A's declaration are refused before evaluation",
                Program([], [Prop("A", own), Prop("B", own with { Properties = L(Prop("P", Body(N(2)))) })], R("A"), R("B")), "A", "B", "P");
            var shared = Body(R("V"));
            Case("HP-42i", "control: one body object S = V declared under two owners with V = 10 and V = 20 is one declaration under two parents: (10, 20)",
                Program([], [Prop("A", BodyWith([Prop("V", Body(N(10))), Prop("S", shared)], R("S"))),
                             Prop("B", BodyWith([Prop("V", Body(N(20))), Prop("S", shared)], R("S")))], R("A"), R("B")), "A", "B", "S");

            // The scope a written block is pre-wired under belongs to the declaration that writes the block (owner
            // decision 2026-12-11, refusing the Codex review's finding 1): the evaluator keeps a pre-wired `open` target's
            // parent and no key reads it apart from that declaration, so before the decision C# cached HP-42j's Y once and
            // read (10, 10) where Lean read (10, 20). HP-42m: the encoder formerly numbered the member of one declaration's
            // copies in two slots (the review's finding 5).
            var openingReader = new Algorithm.User(null, L<ParameterPattern>(), L(Block(opened)), L(Prop("Y", Body(R("Run")))), new OutputBundle([R("Y")]));
            Case("HP-42j", "pre-wired open target: A opens a block under a host parent with V = 10 and its copy B opens the block's copy under one with V = 20, keeping A's declaration: refused before evaluation",
                Program([], [Prop("A", openingReader), Prop("B", openingReader with { Opens = L(Block(reopened)) })], R("A"), R("B")), "A", "B", "Run", "V", "Y");
            var wiredMember = new Algorithm.User(Scope(null, Prop("V", Body(N(10)))), L<ParameterPattern>(), L<Expr>(), L<Property>(), new OutputBundle([N(5)]));
            var memberHolder = BodyWith([Prop("Z", wiredMember)], R("Z"));
            Case("HP-42k", "pre-wired member: A holds Z = 5 under a host parent with V = 10 and its copy B holds Z's copy under one with V = 20, keeping A's declaration: refused before evaluation",
                Program([], [Prop("A", memberHolder), Prop("B", memberHolder with { Properties = L(Prop("Z", wiredMember with { Parent = Scope(null, Prop("V", Body(N(20)))) })) })],
                    R("A"), R("B")), "A", "B", "Z");
            Case("HP-42l", "control: A opens a block under a host parent with V = 10 and its copy B opens a record copy of the block under the SAME host parent object: one written declaration, (10, 10)",
                Program([], [Prop("A", openingReader), Prop("B", openingReader with { Opens = L(Block(opened with { })) })], R("A"), R("B")), "A", "B", "Run", "V", "Y");
            var sharedMember = Body(N(7));
            var (firstP, sharedP, otherP) = (Prop("P", sharedMember), Prop("P", sharedMember), Prop("P", sharedMember));
            var (oneHolder, twoHolder) = (BodyWith([firstP], N(1)), BodyWith([otherP], N(2)));
            Case("HP-42m", "control: copies of two declarations X (own P) and Y (own P) that hold one shared member record P each keep their declaration's slot: (1, 1, 2, 2)",
                Program([], [Prop("A", oneHolder), Prop("B", oneHolder with { Properties = L(sharedP) }),
                             Prop("C", twoHolder), Prop("D", twoHolder with { Properties = L(sharedP) })], R("A"), R("B"), R("C"), R("D")),
                "A", "B", "C", "D", "P");
        }

        // HP-43: THE DUPLICATE NAME RULE OVER THE `open` TARGET'S PROGRAMS (owner decision 2026-12-10, option A-1; Lean
        // `duplicateNameViolation?`, C# `DuplicatePropertyNames`). HP-40's `Mid` declares a name twice, and so does the
        // `Mid` an `open` target steps through here, in either declaration order; both engines refuse the program at
        // admission with `duplicateProperty` for it, whatever the target does: a written dotted step through the name
        // (HP-43a, HP-43b), an inner step (HP-43c), a step below a unique one (HP-43d), a member spelled `Algorithm`
        // (HP-43e) and a private first declaration (HP-43f); a member step of a crossed reference `A = Mid.D` (HP-43g,
        // HP-43h), an inner step (HP-43i), a reference reached by a name run (HP-43j), a reference crossed by a written
        // step's receiver (HP-43k), a member spelled `Algorithm` (HP-43l), and a local-only first declaration (HP-43m);
        // beside a sibling target of the same `open` list (HP-43n) or a farther level's `open` (HP-43o) that provides the
        // name read; with declarations whose members would each fail with their own error (HP-43p); stepping through a
        // unique name beside the duplicate (HP-43u, HP-43v); missing beside two `E`s, written (HP-43w), crossed (HP-43aa)
        // and through the crossed `.Algorithm` (HP-43x); in an `open` list that no lookup consults (HP-43y) and behind an
        // own declaration of the name read (HP-43z). A pre-wired level that declares the head `Mid` twice is named first,
        // before the two `D`s each `Mid` holds, for a written target and a reference's head alike (HP-43q, HP-43r). The
        // controls declare `D` once, written and crossed (HP-43s, HP-43t). (HP-43u, HP-43v, HP-43y and HP-43z returned a
        // value — 5, 5, 5 and 7 — and HP-43w, HP-43x and HP-43aa failed as `unknownProperty`, `unknownName` and
        // `illegalInEval` while the refusal was the member step's.)
        {
            static Algorithm.User Provides(int value) => BodyWith([Public("P", Body(N(value)))], N(0));
            static Property Provider(string name, int value) => Public(name, Provides(value));
            static Property Holder(string name, int value) => Public(name, BodyWith([Provider("Q", value)], N(0)));
            static Algorithm.Alias Reference(Expr target) => new(null, L<Expr>(), L<Property>(), target);
            static Expr MidPath(params string[] steps) => steps.Aggregate(R("Mid"), Dot);
            static Expr Opening(Expr target, Property[] mid, Property[] more, params Expr[] rows)
                => Program([target], [Prop("Mid", BodyWith(mid, N(0))), .. more], rows.Length == 0 ? [R("P")] : rows);
            static Expr Written(Property[] mid) => Opening(MidPath("D"), mid, []);
            static Expr Crossed(Property[] mid) => Opening(R("A"), mid, [Prop("A", Reference(MidPath("D")))]);
            Property[] twoDs = [Provider("D", 1), Provider("D", 2)];
            Property[] twoEs = [Provider("E", 1), Provider("E", 2)];
            static Property MidTwice() => Prop("Mid", BodyWith([Provider("D", 1), Provider("D", 2)], N(0)));
            static Expr OpenedUnder(ScopeCtx scope, Expr target)
                => Program([OpenBlock(scope, [target], Public("Run", Body(R("P"))))], [], R("Run"));

            Case("HP-43a", "duplicate name under an open target, written: open Mid.D over Mid = { public D = { public P = 1 } / public D = { public P = 2 } / 0 } / P refuses D (1 or 2)",
                Written(twoDs), "D", "P");
            Case("HP-43b", "duplicate name under an open target, written, the other order: open Mid.D over D = { P = 2 } then D = { P = 1 } refuses D",
                Written([Provider("D", 2), Provider("D", 1)]), "D", "P");
            Case("HP-43c", "duplicate name under an open target, a written inner step: open Mid.D.Q over two D = { public Q = { public P } } refuses D",
                Opening(MidPath("D", "Q"), [Holder("D", 1), Holder("D", 2)], []), "D", "P");
            Case("HP-43d", "duplicate name under an open target, a written step below a unique one: open Mid.U.D with U declaring D twice refuses D",
                Opening(MidPath("U", "D"), [Public("U", BodyWith(twoDs, N(0)))], []), "D", "P");
            Case("HP-43e", "duplicate name under an open target, a written member spelled Algorithm: open Mid.Algorithm over two Algorithm members refuses Algorithm",
                Opening(MidPath("Algorithm"), [Provider("Algorithm", 1), Provider("Algorithm", 2)], []), "Algorithm", "P");
            Case("HP-43f", "duplicate name under an open target, visibility takes no part: a private first D (notPublicProperty alone) and a public second refuse D",
                Written([Prop("D", Provides(1)), Provider("D", 2)]), "D", "P");
            Case("HP-43g", "duplicate name under an open target, crossed reference: A = Mid.D / open A over two D refuses D (1 or 2)",
                Crossed(twoDs), "A", "D", "P");
            Case("HP-43h", "duplicate name under an open target, crossed reference, the other order: A = Mid.D / open A refuses D",
                Crossed([Provider("D", 2), Provider("D", 1)]), "A", "D", "P");
            Case("HP-43i", "duplicate name under an open target, a crossed inner step: A = Mid.D.Q / open A over two holders refuses D",
                Opening(R("A"), [Holder("D", 1), Holder("D", 2)], [Prop("A", Reference(MidPath("D", "Q")))]), "A", "D", "P");
            Case("HP-43j", "duplicate name under an open target, after a name run: B = A / A = Mid.D / open B refuses D",
                Opening(R("B"), twoDs, [Prop("A", Reference(MidPath("D"))), Prop("B", Reference(R("A")))]), "A", "B", "D", "P");
            Case("HP-43k", "duplicate name under an open target, a reference crossed by a written step's receiver: A = Mid.D / open A.Q refuses D",
                Opening(Dot(R("A"), "Q"), [Holder("D", 1), Holder("D", 2)], [Prop("A", Reference(MidPath("D")))]), "A", "D", "P");
            Case("HP-43l", "duplicate name under an open target, a crossed member spelled Algorithm: A = Mid.Algorithm over two Algorithm members refuses Algorithm, not the runtime link",
                Opening(R("A"), [Provider("Algorithm", 1), Provider("Algorithm", 2)], [Prop("A", Reference(MidPath("Algorithm")))]), "A", "Algorithm", "P");
            Case("HP-43m", "duplicate name under an open target, exposure takes no part: a local-only first D (localOnlyProperty alone) and a second D under A = Mid.D refuse D",
                Crossed([new Property("D", Provides(1), IsPublic: true, PropertyExposure.LocalOnlyConditionalAlgorithm), Provider("D", 2)]),
                "A", "D", "P");
            Case("HP-43n", "duplicate name under an open target, no sibling provider: open Other, Mid.D with Other = { public P = 999 }, a first D providing P = 1 and a second providing only Z refuses D (ambiguousOpen or 999)",
                Program([R("Other"), MidPath("D")],
                    [Prop("Mid", BodyWith([Provider("D", 1), Public("D", BodyWith([Public("Z", Body(N(2)))], N(0)))], N(0))),
                     Prop("Other", Provides(999))],
                    R("P")), "D", "P");
            Case("HP-43o", "duplicate name under an open target, no farther provider: Inner = { open A / P } with A = Mid.D under a root opening Other = { public P = 999 } refuses D",
                Program([R("Other")], [Prop("Mid", BodyWith(twoDs, N(0))), Prop("Other", Provides(999)), Prop("A", Reference(MidPath("D"))),
                    Prop("Inner", new Algorithm.User(null, L<ParameterPattern>(), L(R("A")), L<Property>(), new OutputBundle([R("P")])))],
                    R("Inner")), "D", "P");
            Case("HP-43p", "duplicate name under an open target, neither declaration's members run: D = { P = 1 / 0 } and D = { P = Nope } refuse D (div0 or unknownName)",
                Written([Public("D", BodyWith([Public("P", Body(Div(N(1), N(0))))], N(0))), Public("D", BodyWith([Public("P", Body(R("Nope")))], N(0)))]),
                "D", "P");
            Case("HP-43q", "duplicate name under an open target, the head's level first: open Mid.D under a pre-wired level declaring Mid twice, each with two Ds, refuses Mid",
                OpenedUnder(Scope(null, MidTwice(), MidTwice()), MidPath("D")), "Mid", "P");
            Case("HP-43r", "duplicate name under an open target, a reference's head's level first: R = Mid.D over a pre-wired level declaring Mid twice, each with two Ds; open R refuses Mid",
                OpenedUnder(Scope(Scope(null, MidTwice(), MidTwice()), Prop("R", Reference(MidPath("D")))), R("R")), "Mid", "P");
            Case("HP-43s", "duplicate name under an open target, control: one declaration, open Mid.D / P (1)",
                Written([Provider("D", 1)]), "D", "P");
            Case("HP-43t", "duplicate name under an open target, control: one declaration, A = Mid.D / open A / P (1)",
                Crossed([Provider("D", 1)]), "A", "D", "P");
            Case("HP-43u", "duplicate name beside the step: a unique E beside two Ds, open Mid.E / P refuses D (formerly 5)",
                Opening(MidPath("E"), [.. twoDs, Provider("E", 5)], []), "D", "E", "P");
            Case("HP-43v", "duplicate name beside the step: a unique D beside two Es, A = Mid.D / open A / P refuses E (formerly 5); Mid's body is never entered",
                Crossed([.. twoEs, Provider("D", 5)]), "A", "D", "E", "P");
            Case("HP-43w", "duplicate name beside a miss: a written miss beside two Es, open Mid.D, refuses E (formerly the unknown property D)",
                Written(twoEs), "D", "E", "P");
            Case("HP-43x", "duplicate name beside a miss: a crossed .Algorithm miss beside two Es refuses E (formerly the runtime link, which provides no P: unknownName)",
                Opening(R("A"), twoEs, [Prop("A", Reference(MidPath("Algorithm")))]), "A", "P");
            Case("HP-43y", "duplicate name under an open target no lookup consults: open Mid.D over two Ds refuses D (formerly 5)",
                Opening(MidPath("D"), twoDs, [], N(5)), "D", "P");
            Case("HP-43z", "duplicate name under an open target behind an own declaration: an own P = 7 is read before the opens, and the two Ds refuse D (formerly 7)",
                Opening(MidPath("D"), twoDs, [Prop("P", Body(N(7)))]), "D", "P");
            Case("HP-43aa", "duplicate name beside a miss: A = Mid.D / open A over two Es refuses E (formerly the crossed missing D, illegalInEval)",
                Crossed(twoEs), "A", "D", "E", "P");
        }

        return cases.AsReadOnly();
    }

    /// <summary>
    /// The R-1 families — retained runtime-alias cells HP-19, their <c>open</c> route HP-20, the escaped projection HP-21,
    /// the open-target rule's witnesses HP-22, the returned callables HP-23, the receivers' evidence HP-24, the early-route
    /// witnesses HP-25, the further receiver shapes HP-26, the plain sites' demand order HP-27, the Invoke() executions'
    /// callees HP-28 and the retained alias with no property of its own HP-29 — whose cases also compare
    /// the consumed <c>open</c> selections of their retained cells' computations with Lean (<see cref="OpenConsumptionTrace"/>,
    /// the generated <c>openConsumptions</c>, <c>openReceiverConsumptions</c>, <c>openInvocationReceiverConsumptions</c>,
    /// <c>openReceiverHeadConsumptions</c>, <c>openPlainCallConsumptions</c>, <c>openPlainRouteConsumptions</c> and
    /// <c>openInvokeCalleeConsumptions</c> guards),
    /// the cases that consume none included.
    /// </summary>
    public static IReadOnlyList<string> OpenConsumptionFamilies { get; } = ["HP-19", "HP-20", "HP-21", "HP-22", "HP-23", "HP-24", "HP-25", "HP-26", "HP-27", "HP-28", "HP-29"];

    /// <summary>Whether <paramref name="hostCase"/> belongs to <see cref="OpenConsumptionFamilies"/>.</summary>
    public static bool ObservesOpenConsumptions(HostParentCase hostCase)
        => OpenConsumptionFamilies.Contains(hostCase.Id[..5], StringComparer.Ordinal);

    /// <summary>
    /// KL-07: pairs of comparable cases whose successful values share their neutral text but are
    /// different values. The generated artifact pins each case's <c>kl-struct-v1</c> identity and
    /// also guards that neither case's Lean value has the OTHER case's identity, so substituting
    /// one list for the other fails the structural guard while the neutral guard still passes.
    /// </summary>
    public static IReadOnlyList<(string Left, string Right)> NeutralCollisionPairs { get; } = [("HP-17a", "HP-17b")];
}
