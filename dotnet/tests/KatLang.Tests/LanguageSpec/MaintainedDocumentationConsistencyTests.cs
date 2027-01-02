using System.Text.RegularExpressions;

namespace KatLang.Tests.LanguageSpec;

/// <summary>
/// Keeps the maintained descriptions of KatLang telling one story on the rules the
/// September 2026 pre-release documentation sweep found drifting apart. Behavior is pinned
/// by the executable specification; these checks guard only prose that RESTATES it:
/// <list type="bullet">
///   <item>the operator-precedence ladder, restated in five places, keeps the frozen tier
///   order (<c>or</c> &lt; <c>xor</c> &lt; <c>and</c> &lt; prefix <c>not</c> &lt; the ONE
///   comparison tier &lt; <c>+ -</c> &lt; <c>* / div mod</c> &lt; prefix <c>-</c> &lt;
///   <c>^</c>);</item>
///   <item>the user-facing guides state that indexing is zero-based;</item>
///   <item>no current-rule text uses a formulation that is the SHAPE of a superseded rule:
///   a number glossed as a truth value, <c>not</c> placed against two comparison tiers, or
///   <c>exported</c> — an EXPOSURE classification — used where only the PUBLIC visibility of
///   an <c>open</c> member or the DECLARED members of structural navigation are meant
///   (K1-08: selection never depends on exposure).</item>
/// </list>
/// Historical records (the dated design notes) narrate superseded rules on purpose and are
/// not scanned; tests are not scanned either, because they quote stale shapes to reject them.
/// The alignment manifest and the proof ledger state current rules and current proof status
/// only (their dated history is in git since 2026-11-20), so both are scanned.
/// </summary>
public class MaintainedDocumentationConsistencyTests
{
    /// <summary>Documents that state the CURRENT language rules.</summary>
    private static readonly string[] CurrentRuleDocuments =
    [
        "AGENTS.md",
        "README.md",
        "docs/dotnet.md",
        "docs/cli.md",
        "docs/constitution/reading-guide.md",
        "tutorial.md",
        "KatLang.ebnf",
        ".github/agents/katlang-generator.agent.md",
        "docs/prompts/katlang-generator.txt",
        "docs/design/language-rules/README.md",
        "docs/design/language-rules/syntax.md",
        "docs/design/language-rules/sequences-lists-and-calls.md",
        "docs/design/language-rules/ownership-and-lookup.md",
        "docs/design/language-rules/evaluator-and-hosting.md",
        "docs/design/language-rules/editor-semantics.md",
        "docs/design/language-rules/call-by-need.md",
        "dotnet/src/KatLang/CALLABLES.md",
        "dotnet/src/KatLang/BINDING-ARCHITECTURE.md",
        "dotnet/src/KatLang/SEMANTIC-ALIGNMENT.md",
        "docs/design/formal-correspondence-ledger.md",
    ];

    // RES-08. A structural miss can take an intrinsic route, even in the middle of a path.
    private const string UnconditionalDotFallback =
        @"\bon a miss or possible fallback,\s+count the receiver and fallback expressions\b|"
        + @"\beach intermediate edge whose structural lookup may miss charges its own lexical fallback\b";

    // MOD-10 (second owner decision of 2026-12-29). Why a Grace marker on an opened name is refused names no provider.
    private const string ProviderChangeDelaysGraceReason =
        @"\bat the provider's level or nearer keeps the marker waiting\b|\balso waits if a module's `open` can stand at that level or nearer\b"
        + @"|\ba Grace marker on an opened name if a module `open` can intervene\b|\bthe marker waits if a module may change the provider\b"
        + @"|\bfor a Grace marker the same two conditions settle\b|\bbefore selection under the same two conditions, one provider being enough\b"
        + @"|\bone provider settles why a Grace marker\b";

    // MOD-10 and RUN-03 (owner decision of 2027-01-01). A resource limit is no reason for a required check to wait.
    private const string ExhaustedAnalysisWaits =
        @"\ban? (?:analysis|check) (?:that exceeds|beyond) (?:its|the) (?:analysis )?ledger\b|\bor analysis would exceed a materialization's structural limits\b"
        + @"|\bneed unresolved forwardings, exceed that bound\b|\bafter parsing, only verdicts fixed by the single condition in MOD-10 can make a never-selected branch fail\b"
        + @"|\b(?:analysis|check|verdict)s? (?:that )?(?:reach(?:es)?|exceeds?) (?:a|its|the) (?:resource |static-structure |structural )?(?:limit|budget|ledger)s? (?:also )?waits?\b";

    // Prepared cells and completed values do not justify substituting arbitrary source calls.
    private const string OneRoundRewrite =
        @"\bone (?:`?repeat`? )?iteration equals the direct call\b|one iteration over any callable equals\b|"
        + @"give the same value and emitted count, whatever the step's head";
    private const string CallbackRewrite =
        @"reduce\(\[a, b\], R, i\)`? has the same result value as `?R\(b, R\(a, i\)\)|"
        + @"map\(L, F\)`? (?:is|has the (?:same )?result value(?: as)?) `?\[F\(L\[0\]\)";

    /// <summary>
    /// Formulations that express a superseded rule. Each is narrow on purpose: it matches the
    /// shape the stale rule took, never a topic, so current prose about the same subject is
    /// unaffected.
    /// </summary>
    public static TheoryData<string, string> StaleShapes() => new()
    {
        {
            @"every span belongs to its result's document|the `UndeclaredIdentifier` message gives neither the module URL"
            + @"|the detail in a failed module's import-site summary remains open",
            "losing the separately identified module location (MOD-11)"
        },
        { OneRoundRewrite, "replacing a loop round with a written call (LOOP-07)" },
        { CallbackRewrite, "replacing ready callback arguments with written expressions (HO-03)" },
        {
            @"\blog\(1,\s*-?0\)`?\s+(?:is|gives|returns|=|→)\s+`?-0\b",
            "accepting a zero logarithm base when the value is one (OP-07)"
        },
        {
            @"\blog\(1,\s*(?:\+?Infinity|exp\(20000\))\)`?\s+(?:is|gives|returns|=|→)\s+`?-?0\b"
            + @"|\ba logarithm to the base `Infinity`",
            "leaving an infinite logarithm base unspecified or accepting it at one (OP-07)"
        },
        {
            @"\bliteral whose magnitude exceeds the\s+Decimal128 range\b",
            "testing the written magnitude for overflow before rounding the literal (OP-10)"
        },
        {
            @"\b(?:same-line )?spaces and\s+tabs allowed\b",
            "the incomplete set of whitespace allowed before a selector (SYN-03)"
        },
        {
            @"\bboth random bounds (?:are|must be) (?:read|demanded) before (?:either|any) (?:domain check|bound is checked)\b",
            "deferring the first random bound's domain check until the second read (RAND-03)"
        },
        {
            @"\b(?:output export|the output export check) (?:follows|comes after) (?:both |the )?(?:automatic |source |display )?setting reads\b",
            "checking output export after automatic setting reads (RUN-06)"
        },
        {
            @"\b(?:deferred (?:loads agree|materialization agrees) with eager loading on load cycles|why deferred edges count|counting (?:the )?loads (?:written )?inside other (?:modules' )?branches)\b",
            "unselected branch imports counted for load cycles (MOD-11)"
        },
        {
            @"\bonly a written binding is evidence for a collision before selection\b",
            "completed inferred enclosing parameters excluded from fixed collisions (RES-05)"
        },
        { ProviderChangeDelaysGraceReason, "a possible change of provider delaying a fixed Grace reason (MOD-10, PAR-06)" },
        { ExhaustedAnalysisWaits, "a required check that runs out of resources waiting for selection (MOD-10, RUN-03)" },
        {
            @"\blocal-only carrier(?:'s row| row) (?:keeps|inherits|uses) (?:the using context|(?:its|the) (?:first )?reader's (?:binding )?context)\b",
            "a local-only carrier row inheriting the reader's context (FWD-04, Option A, 2026-12-19)"
        },
        {
            @"\bcall-owned carrier(?:'s row| row) (?:starts|runs) in (?:its (?:first )?reader's context|the context of its first reader)\b",
            "a call-owned carrier row inheriting the first reader's context (FWD-04, Option B, 2026-12-18)"
        },
        {
            @"\bmodule(?:'s)? roots? (?:each )?(?:(?:keep|retain)s? (?:the|their|its) declaring binding|(?:is|are) keyed as (?:a )?local-only|has one cell per reader)",
            "a loaded module root keyed by the reader's binding context (FWD-04, 2026-12-18)"
        },
        { @"\bhost-built\s+duplicates\s+select\s+the\s+(?:first|last)\s+declaration\b", "selecting a repeated parent name during a host-built lookup (G3)" },
        // SPLICE CHARGING (owner decision of 2026-11-30, option C′; C#-only host resource policy): a cache-hit splice
        // charges the source of the cached view's distinct resolved closure, each canonical URL once. So no current text
        // says that a splice charges the module's elaborated weight, everything its own loads charged, or its full
        // cached weight, names the removed `CachedModule.Weight`, or quotes the former diagnostic wording.
        {
            @"\belaborated\s+weight\b|\bof\s+elaborated\s+module\s+source\b|\beverything\s+its\s+own\s+loads\s+charged\b|\bCachedModule\.Weight\b|\bfull\s+cached\s+weight\b",
            "a cache-hit splice charged the module's elaborated weight, once per import path (superseded 2026-11-30: the distinct resolved closure, each canonical URL once)"
        },
        // Canonical sequences are a language guarantee (Q-50, recorded 2026-11-30), and for the Lean evaluator a theorem
        // of whole runs (ledger row E-25: `runResult_canonical`, `production_canonical`). So no current text says that
        // canonical evaluated values are an assumed or unproved runtime invariant, or an implementation invariant.
        {
            @"\bcanonical\s+is\s+the\s+runtime\s+invariant\b|\bcanonicality\s+of\s+evaluated\s+slots\s+is\s+the\s+invariant\b|\bNOT\s+PROVED:\s+that\s+every\s+evaluated\s+value\s+is\s+canonical\b|\bcanonical\s+slots\s+are\s+the\s+intended\s+runtime\s+invariant\b|\bcanonical\s+values\s+the\s+runtime\s+invariant\s+promises\b|\bis\s+not\s+proved\s+canonical\b|\bcanonical-value\s+invariant\s+is\s+(?:asserted|assumed|unproved|not\s+proved)\b|\bone-item\s+sequence[^.;\r\n]{0,60}\bis\s+an\s+implementation\s+invariant\b",
            "canonical evaluated values as an assumed or unproved runtime invariant (superseded by Q-50: a language guarantee, proved for the Lean evaluator, ledger row E-25)"
        },
        {
            @"\b(?:root parse error still permits eager module downloads|other valid imports (?:keep|retain) their (?:ordinary (?:elaboration )?)?schedule|still elaborates a well-formed directive of a document that has)\b",
            "downloads allowed despite root syntax errors (RUN-04)"
        },
        // `load` is reserved for the module directive (Q-62): a source declaration that introduces a binding of
        // that name is ReservedLoadBinding. The former rule, that such a binding is ordinary, neither banned nor
        // warned about, and makes a bare `load` valid, survives only for a host-built tree.
        {
            @"\breal\s+binding\s+named\s+(?:`|'|<c>)?load(?:`|'|</c>)?\s+(?:is|stays|remains)\s+(?:an\s+)?ordinary\b|\bbindings?\s+named\s+(?:`|'|<c>)?load(?:`|'|</c>)?[^.;\r\n]{0,40}\bneither\s+banned\s+nor\s+warned\b|\brejected\s+before\s+the\s+program\s+runs\s+unless\s+the\s+program\s+itself\s+declares\b|\bstays\s+the\s+directive\s+even\s+where\s+the\s+program\s+declares\s+something\s+named\b",
            "a source binding named `load` accepted as ordinary (superseded by Q-62: the name is reserved for the module directive)"
        },
        // Missing root inputs follow output-row order (Q-42, owner decision of 2026-11-28): the rows before the
        // first row that requires an inferred root input run, with their failures and effects. The former rule,
        // that such a root is rejected before any row and no row effect happens, survives only for a root no
        // output row of which requires an input.
        { @"\broot\s+with\s+unresolved\s+implicit\s+parameters\s+fails\s+before\s+any\s+row\b", "a missing root input preempting every row (before Q-42)" },
        { @"\bThis\s+check\s+runs\s+before\s+any\s+root\s+row\s+is\s+evaluated\b", "the root's missing-input check preceding every row (before Q-42)" },
        { @"\bpositioned at the first output row of the root\b", "an unrelated row blamed for a missing input (before Q-42)" },
        // Booleans are a value kind with no numeric encoding: `x == y` is `true`, never `1` (true).
        { @"(?<![\w.])`?[01]`?\s*\((?:true|false)\)", "a number glossed as a Boolean truth value" },
        // Equality and ordering share ONE comparison tier; `not` binds below all six.
        { @"(?:comparison and equality|equality and comparison) operators", "two comparison tiers" },
        // Structural dot navigation selects DECLARED members and then checks accessibility.
        { @"exported structural members?", "exposure-filtered structural navigation" },
        // `open` selects PUBLIC members; exposure is checked on the selected member afterwards.
        { @"\bpublic\s*(?:\+|and)?\s*exported\b", "open selection by exposure" },
        { @"\bexported\s+(?:propert(?:y|ies)|members?)\s+for\b", "public visibility called 'exported'" },
        { @"\bexport(?:ed|s)?\s+(?:\w+\s+){0,3}(?:through|via|by)\s+`?open\b", "public visibility called 'exported'" },
        { @"\bproviders?\s+exports?\b", "public visibility called 'exported'" },
        { @"\bexported\s+(?:clause-style\s+)?APIs?\b", "public visibility called 'exported'" },
        // A binding may wait. An ordinary list finishes before consumption, even for an ignored tail.
        { @"`\[10, 1 / 0\]\[0\]` (?:still )?(?:gives|is|returns) `10`", "selection bypassing list construction" },
        { @"\blists and collection pipelines are evaluated on demand\b|\bevaluates ordinary positions on demand\b|\ba list is lazily read positions\b", "unfinished ordinary data" },
        { @"\b(?:a list of still-suspended positions|remaining, still-uncomputed arguments)\b", "selective access to an unpacked view collector" },
        { @"\b(?:an ordinary list position counts unread|counting a written list reads none)\b", "list width mistaken for successful construction" },
        // Indexing is zero-based (source line/column coordinates are 1-based, a different thing).
        { @"\b(?:one|1)-based\s+(?:index|indexing|selection)\b", "one-based indexing" },
        // Q-03: implicit lifting follows zero-argument acceptance. A callable that works with no
        // arguments is read by its bare name, and lifting never treats its collector like a
        // required parameter.
        { @"\bunchanged\s+for\s+collecting\s+and\s+fixed\s+parameters\s+alike\b", "lifting unchanged for collecting parameters (before Q-03)" },
        // Q-04: automatic parameter forwarding must not change what an existing name refers to. A
        // forwarded parameter belongs to the call interface only; it never joins the parameters
        // a written name can denote, so "completed" signatures no longer re-own written names.
        { @"\bcomplet(?:e|ed)\s+(?:owner\s+)?(?:signatures?|parameters?)\s+include\s+(?:later\s+)?(?:implicit\s+)?forwarding\s+captures\b", "forwarded parameters owning written names (ownership completion before Q-04)" },
        // Q-05: a repeated name is a compatibility constraint over independently supplied
        // arguments. Every occurrence supplies its own value, so no verdict ever sees a
        // valueless contribution, and no binding pairs one argument's value with another's
        // callable.
        { @"\btwo\s+algorithm-channel\s+bindings\s+only\s+when\s+(?:each|both)\s+carr(?:y|ies)\s+a\s+value\b", "valueless repeated contributions accepted beside values (before Q-05)" },
        { @"\balgorithm-only\s+repeat(?:s|ed\s+names?)?\b", "an algorithm-only repeated-name verdict (before Q-05)" },
        { @"P\(5,\s*Inc\)`?\s+binds\b", "a value spliced with another argument's callable (before Q-05)" },
        // Formula lifting is by binding name, regardless of how many times that name occurs in a
        // callee's parameter patterns (September 29 2026, reversing the Q-72 refusal of the same
        // day; narrowed to formulas by the alias and bare-forwarding rules): a callee that
        // repeats a name lifts like any callee — one caller binding per name, supplied to every
        // occurrence — and no front-end diagnostic refuses it.
        { @"\bRepeatedParameterNotForwardable\b", "the removed repeated-name forwarding refusal diagnostic (Q-72, reversed)" },
        { @"\bcannot\s+be\s+forwarded\s+implicitly\b", "the repeated-name forwarding refusal (Q-72, reversed)" },
        { @"\bno\s+implicit\s+forwarding\s+into\s+a\s+repeated-name\s+callee\b", "the repeated-name forwarding refusal (Q-72, reversed)" },
        { @"\bnever\s+(?:takes?|participates?)\s+(?:part\s+)?in\s+implicit\s+(?:parameter\s+)?(?:forwarding|lifting)\b", "a callee excluded from implicit forwarding (Q-72, reversed)" },
        // PV-05 / PV-19 / PV-20: builtin call assembly respects argument roles. A callback slot is
        // never value-evaluated merely because it was supplied, so no value outcome can fall
        // through to it; `reduce`'s `initial` is an ordinary value control.
        { @"\bcallback\s+fall-?through\b", "a builtin callback slot's value fall-through (before PV-19)" },
        { @"\bcallback\s+slot'?s\s+eager\b", "an eager value attempt in a builtin callback slot (before PV-19)" },
        { @"`?initial`?\s+shares\s+the\s+algorithm\s+metadata\s+kind", "reduce's initial as an algorithm-kind slot (before PV-05)" },
        // PV-11: an open target is an open form ALL the way down — the head of a dotted path is
        // validated like a bare target — so no parser check "passes" a target by its outer node.
        { @"\bpass(?:es|ing)\s+(?:that|the)\s+(?:parser|outer(?:[- ]dot)?[- ]form)\s+check\b", "an open target validated by its outer node only (before PV-11)" },
        // PV-24: clause-family opens are branch-owned; a family owns no opens of its own.
        { @"\bopens\s+list\s+is\s+taken\s+from\s+the\s+first\s+branch", "a clause family owning its first branch's opens (before PV-24)" },
        // Structural patterns select the value kind they destructure (September 29 2026): a
        // sequence pattern opens sequence values only, a list pattern list values only, a scalar
        // is never a one-item structure, and a one-item sequence pattern is invalid source.
        { @"(?<!\bno\s{1,3})\bscalar\s+one-item\s+fallback\b", "a structural pattern's scalar one-item fallback (before the structural kind law)" },
        { @"\bsequenceValuePatternItems\b", "the kind-blind structural pattern opener (before the structural kind law)" },
        { @"\bpatternSequenceValueMembers\b", "the family matcher's scalar arm (before the structural kind law)" },
        { @"\bsingleton\s+sequence-value\s+(?:fallback|normalization)\b", "a singleton sequence pattern binding a whole value (before the singleton rule)" },
        { @"\blist\s+patterns\s+are\s+deferred\b", "clause families without list patterns (before the structural kind law)" },
        { @"\bsequence(?:-value)?\s+patterns?\s+(?:also\s+)?opens?\s+(?:a\s+|the\s+)?(?:list|sequence\s+or\s+(?:a\s+)?list)\b", "a sequence pattern opening a list (before the structural kind law)" },
        // The alias and bare-forwarding rules (FWD-02, September 29–30 2026): a lone bare row is an
        // CALLABLE ALIAS of the callable it names or BARE FORWARDING — each parameter supplied by name
        // from an existing compatible binding, never completed by the callee's binder names into a
        // new signature. Formula lifting keeps forwarding by binding name.
        { @"`?\b(?:Some|Alias|A)\s*=\s*P`?\s+(?:is|elaborates\s+to|becomes)\s+`?(?:Some|Alias|A)\(x\)\s*=\s*P\(x,\s*x\)", "an alias of a repeated-name callee deduplicated by binding name (before the alias rule)" },
        { @"`?\bG\(x\)\s*=\s*Single`?\s+(?:is|elaborates\s+to|becomes)\s+`?G\(x\)\s*=\s*Single\(\[x\]\)", "a lone row completed by the callee's binder name (before the alias and bare-forwarding rules)" },
        { @"\bAlias\s*=\s*Cnt`?\s+(?:is|elaborates\s+to|becomes)\s+a\s+zero-parameter\s+property", "a zero-parameter alias of a collecting-only callable (Q-03's alias clause, before the alias rule)" },
        // The unified formula-lifting law (September 30 2026): a formula lifts a reference whenever
        // its immediate consumer uses it as a VALUE and the callable it resolves to — whatever its
        // category and route — has a lifting signature; builtin value slots, capture elements and
        // nested argument expressions are value positions, and clause families lift when their
        // clauses name them.
        { @"\bnever\s+implicitly\s+forwarded\b", "opened callables excluded from formula lifting (before the unified law)" },
        { @"\bregistry-strict\s+Math\s+positions\s+lift\b", "only Math arguments lifting among call arguments (before the unified law)" },
        { @"\bProcessValueDemandingArgumentBundle\b", "the removed Math-only value-context lifting helper (before the unified law)" },
        { @"\bclause\s+famil(?:y|ies)\s+(?:is\s+|are\s+)?(?:still\s+)?never\s+lifted\b", "clause families excluded from formula lifting (before the unified law)" },
        { @"\bcapture\s+rows?\s+(?:intentionally\s+)?(?:do|does)\s+not\s+lift\b", "capture elements excluded from formula lifting (before the unified law)" },
        { @"\blifting\s+a\s+bare\s+Math\s+function\s+(?:stays|is)\s+route-based\b", "route-based Math lifting (before the unified law)" },
        // Callable aliases are binding indirection (October 1 2026): `A = F` is a second name for F's
        // callable — no wrapper, no inherited signature, no rebuilt call — for EVERY callable that
        // declares parameterized structure, whatever route reached it; a zero-parameter target is read.
        { @"\bexact\s+alias(?:es)?\b", "the exact-alias wrapper (before callable aliases as binding indirection)" },
        { @"\bInheritsCalleeSignature\b", "the alias's inherited-signature flag (before binding indirection)" },
        { @"\baliasesLoneBareReference\b|\bsourceCall\b", "the Lean wrapper-alias specification (before binding indirection)" },
        { @"\balias(?:es)?\s+inherits?\s+(?:the\s+|its\s+)?(?:callee'?s|target'?s)\s+(?:patterns|signature|parameters)\b", "an alias inheriting its callee's signature (before binding indirection)" },
        { @"\bnot\s+alias\s+or\s+forwarding\s+targets\b", "route-based lone-row alias eligibility (before binding indirection)" },
        { @"\bC\s*=\s*count`?\s+stays\s+(?:a\s+zero-parameter|an\s+ordinary)\s+property\b", "a builtin's lone row as a zero-parameter property (before binding indirection)" },
        // X-23 (October 2026): a loop-state mismatch whose step contributes no parameter label is
        // reported by that binding fact alone. Its one payload cannot tell a zero-parameter
        // algorithm from a clause family, a builtin, an alias of either or a value, so no text
        // explains it as a step that has no parameters.
        { @"\bbecause\s+the\s+step\s+has\s+no\s+parameters\b", "the false loop-step explanation (before X-23)" },
        // Q-09 (October 4 2026). Q-09b: limits observe a run; they never choose how it runs, so no
        // text says a configured budget selects, disables or forces an evaluation strategy.
        // Q-09a: host-stack headroom is not semantic — the async twin can stop shallower OR deeper
        // than the synchronous evaluator — and no depth limit is calibrated against the host stack
        // (X-34). `LimitDocumentationContractTests` pins the positive statements in the shipped
        // XML documentation.
        { @"\b(?:budgets?|limits?)\s+(?:\w+\s+){0,4}(?:selects?|disables?|forces?)\s+(?:the\s+)?(?:generic|loop\s+planning|(?:sequence[- ]pipeline\s+)?fusion|optimi[sz])", "a configured limit selecting an evaluation strategy (before Q-09b)" },
        { @"\bcan\s+change\s+which\s+internal\s+evaluation\s+strategy\s+runs\b", "a configured limit selecting an evaluation strategy (before Q-09b)" },
        { @"\balways\s+(?:\w+\s+){0,6}(?:earlier|shallower)\b", "a host-stack backstop that always fires earlier on one route (before Q-09a)" },
        { @"\bmeasured\s+margin\b|\b\d+(?:\.\d+)?x\s+\((?:Debug|Release)\)", "a portable calibrated stack-safety margin (before X-34)" },
        { @"calibrat\w*[^.;]{0,60}\b(?:depth\s+ceiling|depth\s+limit|depth\s+envelope|MaxSupportedDepth|MaxDepth)\b", "a depth limit calibrated against the host stack (before X-34)" },
        { @"\b(?:MaxSupportedDepth|depth\s+ceiling|depth\s+limit|depth\s+envelope)\b[^.;]{0,60}\bcalibrat", "a depth limit calibrated against the host stack (before X-34)" },
        // Q-24 (October 4 2026): a loop step's parameter patterns bind the incoming state only; its
        // row supply is the next state and NO pattern category repacks a spread row. The packing
        // and the machinery that existed only to compute its flag are deleted, never to return.
        { @"\bpack(?:s|ed|ing)?\s+(?:a\s+|its\s+|the\s+)?top-level\s+(?:output\s+)?spread\b", "pattern-triggered loop-output packing (before Q-24)" },
        { @"\bpacked[\s-]+(?:next-state\s+)?slot\b", "pattern-triggered loop-output packing (before Q-24)" },
        { @"\b(?:requiresPatternBinding|hasRepeatedParameterNames|[Pp]reserveSequenceSpreadExpressionBoundaries|ShouldPreserveLoopStepSequenceSpreadExpressionBoundaries|SelectGenericLoopStepBinding|GenericLoopStepBindingShape|GenericLoopStepBindingSelection|FlatCollectingBindingLayout|TryGetFlatCollectingBindingLayout)\b", "the retired loop-output packing machinery (before Q-24)" },
        // Q-26 (October 4 2026): a completed `while`/`repeat` is an ordinary value boundary — ONE
        // value with count valueCount at every receiver — so no text lists loop results among the
        // non-boundaries, lets a loop row emit its slots, or keeps SUP-01's nested-loop exception.
        { @"\bNOT\s+value\s+boundaries\b[^.]{0,200}\bwhile`?/`?repeat\b", "loop results listed as not a value boundary (before Q-26)" },
        { @"\bmulti-slot\s+loop\s+(?:result|state)\s+(?:may\s+)?emits?\s+(?:several|its|k)\b", "a loop result emitting its slots as rows (before Q-26)" },
        { @"\bwhich\s+(?:intentionally\s+)?preserve\s+multi-slot\s+loop\s+state\b", "a loop result keeping its slot count (before Q-26)" },
        { @"\bsole\s+exception:\s+a\s+nested\s+loop\s+row\b", "SUP-01's nested-loop step-row exception (before Q-26)" },
        { @"\bcontributes\s+its\s+k\s+(?:state\s+)?slots\b", "a nested loop row contributing its slots (before Q-26)" },
        // Q-23 (October 2026): a loop step is an ordinary callable invoked over the current state
        // supply. Any callable is eligible — a clause family dispatches its clauses, a builtin runs
        // through its argument roles — so no text restricts steps by category or recommends a
        // wrapper to make a family or builtin a step.
        { @"\b(?:clause[- ]famil(?:y|ies)|builtins?)\s+(?:is|are)\s+(?:not|never)\s+(?:a\s+|an\s+)?(?:valid\s+|eligible\s+)?(?:loop\s+)?steps?\b", "a loop step restricted by callable category (before Q-23)" },
        { @"\bwrap\w*\s+(?:a\s+|the\s+)?(?:clause[- ]family|family|builtin)\s+(?:\w+\s+){0,4}as\s+a\s+(?:loop\s+|while\s+|repeat\s+)?step\b", "a wrapper required to use a family or builtin as a loop step (before Q-23)" },
        { @"\b(?:only|just)\s+(?:a\s+)?user(?:-defined)?\s+(?:algorithms?|callables?)\s+(?:can|may)\s+be\s+(?:a\s+)?(?:loop\s+)?steps?\b", "a loop step restricted to user algorithms (before Q-23)" },
        // Q-27 + Q-06 (October 5 2026): an evaluation error names the first contract the operation
        // cannot satisfy. `first`/`last` ARE selections, so the selection laws are total (errors
        // included) and an empty `first` is BadIndex, never an arity error; a value in an invoking
        // slot is NotAnAlgorithm, never an arity error against an invented zero-parameter thunk.
        { @"wherever\s+(?:the\s+selection\s+is\s+)?valid", "the selection laws restricted to valid selections (before Q-27)" },
        { @"first\(\(\)\)`?\s+(?:is|gives|reports)\s+(?:an?\s+)?`?(?:arity|ArityMismatch|BadArity)", "an empty `first` as an arity error (before Q-27)" },
        { @"arity\s+error\s+on\s+the\s+value\s+thunk", "a value callback reported as the arity of an invented thunk (before Q-06)" },
        // Q-16 G-O (October 7 2026): Grace is an owner-local ordering weight that requires an OWN
        // inferred parameter — eligibility, never movement (a saturated marker is valid) — and a
        // clause branch is closed at its OWN level only, so an algorithm nested in a branch keeps its
        // Grace. No current text demands that a marker move, quotes the retired messages, or bans
        // Grace from everything lexically inside a branch body.
        { @"\bGRACE\s+MUST\s+BE\s+EFFECTIVE\b", "Grace validity worded as effectiveness (F10's wording before Q-16 E)" },
        { @"\bGrace\s+has\s+no\s+effect\s+on\b", "the retired ineffective-Grace message (before Q-16)" },
        { @"\bmarker\s+that\s+could\s+reorder\s+nothing\s+is\s+an?\s+error\b", "every non-moving Grace marker as an error (before Q-16 E)" },
        { @"\bGrace\s+is\s+not\s+allowed\s+in\s+(?:conditional\s+)?(?:clause\s+)?branch\s+bod(?:y|ies)\b", "the lexical branch-body Grace ban (before Q-16 O)" },
        { @"\bGrace\b[^.]{0,20}\b(?:not\s+permitted|forbidden|not\s+allowed)\s+in\s+(?:both\s+)?(?:branch\s+)?patterns\s+(?:or|and)\s+(?:branch\s+)?bodies\b", "Grace banned from whole branch bodies (before Q-16 O)" },
        { @"\bno\s+Grace\s+in\s+(?:conditional\s+)?branch\s+bod(?:y|ies)\b", "Grace banned from whole branch bodies (before Q-16 O)" },
        // X-49 (October 8 2026): the multi-marker Grace ORDER is decided — postfix movers first, from
        // the last-occurring, then prefix movers from the first-occurring, residual weights kept —
        // and weights are exact unbounded integers. No current text calls the order an undecided
        // candidate, names the retired position-cursor procedure, or describes clamped weights.
        { @"\bApplyGraceReordering\b", "the retired position-cursor Grace ordering procedure (before X-49)" },
        { @"\bcandidate\s+X-49\b", "the multi-marker Grace order as an undecided candidate (before X-49)" },
        { @"\bmulti-marker\s+(?:order|iteration)\b[^.]{0,60}\b(?:is\s+unchanged|is\s+the\s+implementation's|does\s+not\s+fully\s+determine)", "the multi-marker Grace order left to the implementation (before X-49)" },
        { @"\bGraceWeightEffect\b|\bint-saturating\s+(?:grace\s+)?(?:weights?|additions?)\b", "int-saturating Grace weight arithmetic (before X-49)" },
        // X-49 F1: equal weights preserve relative order. Translation of a contiguous run as a
        // unit requires every outside weight to be zero; other movers can split the run.
        { @"\bneighbours\s+marked\s+the\s+same\s+way\s+move\s+together\b", "the unconditional same-marked-neighbours group claim (X-49 F1)" },
        { @"\bequally\s+marked\s+runs\s+move\s+as\s+a\s+unit\b", "the unconditional equally-marked-run group claim (X-49 F1)" },
        { @"\badjacent\s+names\s+with\s+one\s+common\s+weight\s+move\s+as\s+a\s+unit\b", "the unconditional adjacent-equal-weight group claim (X-49 F1)" },
        // Q-33 (decided 2026-10-09) and issue #183 (2026-10-14): a line-final star is classified by
        // attachment — attached it is a completed spread, detached it is multiplication whose
        // continuation is ordinary expression parsing with ordinary precedence (`x, y = V *` newline
        // `x + y` is `(V * x) + y`). The layout is law with no warning or error. No current text
        // makes the next line the star's operand as such, reopens the question, or carries the
        // rejected Q-33 prototypes' switches or wording.
        { @"\bmultipl(?:y|ies|ying)\s+by\s+the\s+(?:next|following)\s+(?:physical\s+)?(?:line|row)\b", "a line-final star multiplying by the next line as such (Q-33 wording correction A)" },
        { @"\b(?:next|following|that)\s+(?:physical\s+)?line\s+(?:is|becomes|forms)\s+(?:its|the(?:\s+star's)?)\s+(?:whole\s+)?(?:right\s+)?operand\b", "the next line as the star's operand (Q-33 wording correction B)" },
        { @"\b(?:Q-33|F13b)\b[^.]{0,60}\b(?:remains\s+open|is\s+(?:still\s+)?(?:open|undecided|unresolved)|open\s+(?:language-design\s+)?question)\b", "the line-final star layout as an open question (before Q-33)" },
        { @"\bKATLANG_Q33_POLICY\b|\bQ33(?:Policy|Warn\w*|Forces\w*|StarIsAttached)\b|\btouches\s+its\s+operand\s+(?:and\s+ends\s+the\s+line|at\s+the\s+end\s+of\s+a\s+line)\b", "a rejected Q-33 prototype policy, warning, or error (the owner kept P0)" },
        // Issue #183 (owner decision 2026-10-14) superseded Q-65's unconditional line-final
        // multiplication subrule: no current text says every physical line-final star multiplies,
        // that EOF cannot end a spread, that `7*` at EOF is a missing operand, that the attached and
        // detached line-final spellings both multiply, or that spread needs same-line closure.
        { @"\bphysical\s+line-final\s+star\s+(?:always\s+)?announces\s+multiplication\b", "every physical line-final star as multiplication (superseded by issue #183)" },
        { @"\bEOF\s+(?:is\s+not\s+a\s+spread\s+(?:boundary|delimiter)|cannot\s+(?:silently\s+)?close\s+(?:it\s+)?as\s+spread)\b", "EOF never ending a spread (superseded by issue #183)" },
        { @"`7\*`\s+at\s+(?:EOF|the\s+end\s+of\s+the\s+program)\s+(?:is|reports)\s+a\s+missing", "an attached `7*` at EOF as a missing operand (superseded by issue #183)" },
        { @"`A\*`\s+newline\s+`B`\s+and\s+`A\s\*`\s+newline\s+`B`\s+(?:both\s+)?multipl", "attached and detached line-final stars both multiplying (superseded by issue #183)" },
        { @"\bspread\s+(?:requires|needs)\s+(?:an\s+)?explicit\s+same-line\s+(?:closure|boundary)\b", "spread requiring explicit same-line closure (superseded by issue #183)" },
        // Q-25 (decided 2026-10-10, Option B): a `map` transform or `reduce` step returns its
        // ORDINARY call result — several rows are one sequence value, `()` and `[]` are ordinary
        // values, nothing is spread — so no current text demands that a mapper or reducer emit
        // exactly one value, calls a multi-row reducer result invalid, or keeps the strict
        // single-value callback contract.
        { @"\b(?:mappers?|transforms?|reducers?|steps?)\s+must\s+(?:emit|return)\s+exactly\s+one\b", "a callback result restricted to one emitted value (before Q-25)" },
        { @"\breducers?\s+emits?\s+exactly\s+one\s+accumulator\b", "a reducer restricted to one emitted accumulator value (before Q-25)" },
        { @"\binvalid\s+as\s+a\s+reducer\s+result\b", "a multi-row reducer result as invalid (before Q-25)" },
        { @"\bstrict\s+single-value\s+`?map`?\b|\bsingle-element\s+contract\b", "the strict single-value map/reduce callback contract (before Q-25)" },
        // X-18 (closed by the owner 2026-10-10, confirming the Model-C law): supply FORMATION is shared
        // by every callee, DEMAND is not. An explicit spread runs while the supply is formed, cardinality
        // is checked before any ordinary argument is demanded, and each callee — a user body and its
        // inspecting patterns, a builtin through its argument roles — demands only what it uses, in its
        // own order. So no current text says that every written slot is evaluated exactly once or before
        // the arity check, that arguments are evaluated left to right, or that a clause family evaluates
        // its arguments before matching.
        { @"\b(?:each|every)\s+written\s+(?:argument\s+)?slot\s+(?:is\s+)?evaluated\s+exactly\s+once\b", "every written slot evaluated exactly once (before Model C; X-18)" },
        { @"\bleft-to-right\s+argument(?:s\b|\s+evaluation\b)", "left-to-right argument evaluation (before Model C; X-18)" },
        { @"\bevery\s+written\s+(?:argument\s+)?slot\s+is\s+evaluated\s+before\b", "every written slot evaluated before the arity check (before Model C; X-18)" },
        { @"\barguments\s+are\s+evaluated\s+and\s+matched\b", "a clause family evaluating its arguments before matching (before Model C; X-18)" },
        { @"\b(?:all|every|each)\s+(?:of\s+(?:the|its)\s+)?(?:call\s+)?arguments?\s+(?:are|is)\s+evaluated\b[^.]{0,40}\bleft[- ]to[- ]right\b", "every argument evaluated left to right (before Model C; X-18)" },
        // Q-37 (owner decision 2026-10-11): the OUTERMOST successful property-style evaluation of a cache
        // key owns its entry; a re-entrant read of an active key evaluates but never publishes. So no current
        // text says that the first successful completion owns the entry or that re-entrant/recursive reads
        // merely fail to replace a first entry.
        { @"\bfirst\s+successful\s+completion\s+owns\b", "the first successful completion owning the cache entry (before Q-37)" },
        { @"\bre-?entrant\s+reads?\b[^.]{0,80}\bnever\s+replaces?\b", "re-entrant reads that merely never replace the first entry (before Q-37)" },
        { @"\bnot\s+replace\s+the\s+first\s+successful\s+entry\b", "recursive reads that do not replace the first successful entry (before Q-37)" },
        // R8/X-13 (2026-10-12): Lean theorem names retired because the name claimed more than the
        // statement proved (a dot-call, forwarding or selection law that was argument preparation, a
        // congruence or a historical-binder instance), or renamed to state their scope. Current-rule
        // text cites the current names; the old-to-new mapping is the dated R8 entry in the git history of
        // SEMANTIC-ALIGNMENT.md. Names still borne by CoreArityAlgebraProofs algebra checks are not listed.
        {
            @"(?<![\w?])(?:"
            + "a_number_is_one_position|alias_cache_key_is_alias_binding|alias_chain_normalizes|"
            + "alias_of_builtin_forwards_by_the_builtin_names|alias_roles_are_target_roles|"
            + "alias_without_forwarding_contract_cannot_bare_forward|alias_zero_parameter_target_is_read|"
            + "asBool_pair_none|bare_forwarding_source_kind_decides_the_spread|"
            + "bare_reference_lifts_iff_not_cacheable|binder_accepts_empty_supply_iff_minimum_zero|"
            + "builtin_minimum_payload_is_the_first_accepted_supply|call_fixed_single_list_rejected|"
            + "call_fixed_single_sequence_rejected|call_variadic_single_list_preserved|"
            + "call_variadic_single_sequence_preserved|callback_is_the_ordinary_call|"
            + "callee_projection_is_supplied_projection|capture_eq_normalize_sequenceValue|"
            + "capture_items_of_canonical|collector_binder_empty_supply_is_empty_list|"
            + "collector_binder_empty_supply_rejects_required_prefix|"
            + "collector_binder_lone_segment_after_suffix_is_exact|"
            + "collector_binder_multi_item_segment_after_suffix_is_exact|"
            + "collector_binder_two_written_items_are_exact|collector_collects_spread_items_exactly|"
            + "collector_fixed_parameter_binds_value_unchanged|collector_materialization_is_collect_segment|"
            + "collectors_in_their_own_groups_are_valid|deconstruct_scalar_is_one_item|"
            + "deconstruct_valueless_right_hand_side_is_its_own_failure|"
            + "dot_call_uses_same_collector_binding_as_plain_call|dot_receiver_count_never_satisfies_arity|"
            + "dot_receiver_fixed_binds_value|dot_receiver_is_one_collected_item|"
            + "dot_receiver_with_suffix_is_one_collected_item|empty_sequence_depth_is_canonical|"
            + "empty_sequence_is_sequenceValue_empty|"
            + "failed_slot_binds_its_failure_beside_the_algorithm_channel|"
            + "fixed_binder_empty_supply_rejects_with_exact_count|flat_binding_arity_reports_complete_supply|"
            + "flat_fixed_parameter_preserves_supplied_value|forwarding_resupplies_the_collected_items|"
            + "lone_collecting_list_call_and_deconstruct_differ|"
            + "lone_collecting_list_call_grouped_and_spread_differ|"
            + "lone_collecting_seq_call_and_deconstruct_differ|"
            + "lone_collecting_seq_call_grouped_and_spread_differ|nameable_family_reference_lifts|"
            + "nested_list_collector_collects_every_cardinality|nested_list_pattern_binds_one_element|"
            + "nested_list_pattern_rejects_sequence|nested_pair_pattern_rejects_three_element_sequence|"
            + "nested_sequence_pattern_rejects_list|nested_sequence_pattern_rejects_scalar|"
            + "repeated_capture_success_requires_every_value|"
            + "repeated_capture_valueless_first_fails_with_its_own_outcome|"
            + "repeated_capture_valueless_second_fails_with_its_own_outcome|"
            + "repeated_name_complete_binding_is_permutation_invariant|"
            + "repeated_name_failure_is_permutation_invariant|repeated_name_success_callables_agree|"
            + "repeated_name_success_has_no_callable_identity_conflict|"
            + "repeated_name_with_a_collector_is_invalid_while_fixed_repeats_are_constraints|"
            + "selection_origin_does_not_change_collector_binding|shared_collecting_name_is_one_valid_binding|"
            + "unknown_builtin_position_is_a_value_only_when_every_slot_is|"
            + "value_control_reports_its_recorded_failure|valued_slot_binds_its_value_and_no_failure|"
            + "variadic_is_lone_collecting|variadic_single_collecting_binds_collect"
            + @")(?![\w?])",
            "a Lean theorem name retired by R8/X-13"
        },
        // Historical Ready-binder retirement (owner decision, 2026-10-12): the pre-Model-C
        // completed-input fixture lean/HistoricalReadyBinding.lean, every theorem stated over it
        // (the historical_* and bindParameterPatternList_* families, wildcard spellings included),
        // the laws-only definitions left without a user (bindCallableArguments and its theorems,
        // CallableArgumentBindings, isFunctionShaped, repeatsAtLevel, bindsName / anyBindsName, the
        // fixture's findCollecting, repeatedMergeStep, the laws-file fixtures) and the retired
        // two-binder guard are deleted; git history keeps them. Current-rule text cites the
        // production Model-C laws instead; the dated R8 and retirement entries in the git history of
        // SEMANTIC-ALIGNMENT.md keep the record.
        {
            @"\bHistoricalReadyBinding\b|(?<![\w?])(?:historical_(?:(?:binder|bind_params|repeated_name)\w*|\*)|"
            + @"bindParameterPatternList_(?:\w+|\*)|bindCallableArguments(?:_(?:\w+|\*))?|CallableArgumentBindings|"
            + "isFunctionShaped|repeatsAtLevel|bindsName|anyBindsName|findCollecting|repeatedMergeStep|"
            + "singleVariadicSignatureForArityLaw|mixedVariadicSignatureForArityLaw|RepeatedBindingChannelAgreement|"
            + @"repeatedCapturePair|realCallbackBinderMatchesOrdinaryValueSupply)(?![\w?])",
            "the retired historical Ready binder, one of its theorems, or a laws-only definition retired with it (2026-10-12)"
        },
        // P3 maintenance cleanup (2026-10-13): dead evaluator infrastructure is deleted; git history
        // keeps it. The Lean clause-call matchers superseded by the Model-C family dispatcher
        // (matchCallPattern, matchCallBranches) and their counted twins (matchCounted*; the Lean name
        // matchCountedPattern is matched case-sensitively, so the deleted C# twin's spelling
        // MatchCountedPattern, which current prose records as deleted with Model C, is not flagged),
        // and the legacy algorithm-tier failure channel with its readers (Lean
        // AlgBinding.valueFailure?, AlgEnv.lookupBinding, parameterValueFailure?,
        // argumentParameterValueFailure?; C# ParameterValueFailure, ParameterHasValueOutcome,
        // LookupAlgBinding). The dated P3 entry in the git history of SEMANTIC-ALIGNMENT.md keeps the record.
        {
            @"(?<![\w?])(?:matchCallPattern|matchCallBranches|matchCountedPatternInto|matchCountedStructureInto|"
            + @"matchCountedCallPattern|matchCountedCallBranches|(?-i:matchCountedPattern)|lookupBinding|"
            + @"parameterValueFailure\?|ParameterValueFailure|ParameterHasValueOutcome|LookupAlgBinding)(?![\w?])|"
            + @"(?<![\w?])(?:argumentParameterValueFailure|valueFailure)\??(?![\w?])",
            "dead evaluator infrastructure removed by the P3 maintenance cleanup (2026-10-13)"
        },
        // Retired parameter tiers (2026-10-13): after Model C no production binding site wrote the
        // algorithm-channel tier or the counted callback-parameter tier in either engine, so both
        // were retired together — Lean AlgEnv / AlgBinding / CountedParamEnv with the EvalCtx fields
        // algEnv / countedParamEnv and withAlgEnv / withCountedParamEnv; C# AlgEnv /
        // CountedParamEnv, ShadowAlgEnv, ShadowCountedParamEnv, LookupAlg, LookupCountedParam,
        // WithAlgEnv / WithCountedParamEnv, the activation and cache-key identities of both tiers,
        // and the loop planner's TryFindCountedParam / GetCountedParamSlot. A parameter's VALUE and
        // CALLABLE identity are its supplied cell's. (The planner's live NeedParameter rendering
        // "CountedParamSlot(name)" is not a retired name.) The dated entry in the git history of
        // SEMANTIC-ALIGNMENT.md keeps the record.
        {
            @"(?<![\w?])(?:AlgEnv|AlgBinding|CountedParamEnv|withAlgEnv|withCountedParamEnv|ShadowAlgEnv|"
            + "ShadowCountedParamEnv|LookupAlg|LookupCountedParam|AlgorithmEnvironmentIdentity|"
            + @"CountedParamEnvironmentIdentity|CountedEnvironmentIdentity|TryFindCountedParam|GetCountedParamSlot)(?![\w?])",
            "a parameter tier retired on 2026-10-13 (the algorithm-channel and counted tiers)"
        },
        // The dead Lean helper resolveArgAlgsWithSequenceSpread (2026-10-13): Model C made a
        // builtin's arguments the call's ordinary need cells (formNeedSupply in the builtin arm of
        // evalResolvedCallCounted) and left the helper without a caller, so it is deleted like its
        // pre-Model-C per-slot resolver resolveArgAlgExpr; git history keeps both. Current-rule text
        // cites the need cells instead. Both Lean names are matched case-sensitively, so the LIVE
        // C# method ResolveArgAlgsWithSequenceSpread (it delegates to ResolveNeedSupply) is not
        // flagged. The dated entry in the git history of SEMANTIC-ALIGNMENT.md keeps the record.
        {
            @"(?<![\w?])(?-i:resolveArgAlgsWithSequenceSpread|resolveArgAlgExpr)(?![\w?])",
            "the dead Lean helper resolveArgAlgsWithSequenceSpread (retired 2026-10-13) or its per-slot resolver resolveArgAlgExpr (deleted by Model C)"
        },
        // Dead builtin-argument infrastructure (2026-10-13): since Model C every argument a builtin
        // receives is a supplied need cell, so the machinery for hand-built spread-marked arguments
        // and for a named callable carried beside an argument's value side had no production writer.
        // Retired: Lean applyBuiltinResolved, requireCallableValues, expandSequenceSpreadBuiltinArguments
        // (C# ExpandSequenceSpreadBuiltinArguments with its Async twin), CallableCallItem.skipMissingValue,
        // ResolvedArgumentAlgorithm.spreadsSequence / .callable? / .invoked (C# SpreadsSequence /
        // Callable / InvokedAlgorithm / PreparedValue), C# VariadicCallItem.PreparedValue,
        // AlgorithmArg.Callable / InvokedAlgorithm and BuildCallableCallItemsAsync. Every retired
        // name is matched as a whole word in any spelling (`arg.invoked`, `` `invoked` ``,
        // `arg.PreparedValue`), except the field names a LIVE member shares: CallableCallItem.callable?
        // and VariadicCallItem.Callable (a failed VALUE demand's projection) stay live, so the
        // retired callable? / Callable is matched only through its retired owner
        // (ResolvedArgumentAlgorithm., AlgorithmArg.). ExpectPreparedValueSuffixArg is no whole-word
        // PreparedValue. The dated entry in the git history of SEMANTIC-ALIGNMENT.md keeps the record.
        {
            @"(?<![\w?])(?:applyBuiltinResolved|requireCallableValues|expandSequenceSpreadBuiltinArguments(?:Async)?|"
            + @"BuildCallableCallItemsAsync|skipMissingValue|spreadsSequence|InvokedAlgorithm|PreparedValue)(?![\w?])|"
            + @"\.invoked(?![\w?])|`invoked`|"
            + @"(?<![\w?])(?:ResolvedArgumentAlgorithm|AlgorithmArg)\.callable\??(?![\w?])",
            "dead builtin-argument infrastructure retired on 2026-10-13 (spread-marked arguments, the named-callable side channel, prepared argument values)"
        },
        // The dead C# reification counter (2026-10-13): Model C deleted CountedArgAlgorithm, the
        // only caller of EvaluationObservations.RecordCountedArgumentReification, when an evaluated
        // value became Ready data with no CALLABLE identity (NEED-06, Q-06). The recorder then had
        // no caller, CountedArgumentReificationCount was always zero, and both are retired. The
        // dated entry in the git history of SEMANTIC-ALIGNMENT.md keeps the record.
        {
            @"(?<![\w?])(?:RecordCountedArgumentReification|CountedArgumentReificationCount)(?![\w?])",
            "the reification counter retired on 2026-10-13 (EvaluationObservations.CountedArgumentReificationCount and its recorder)"
        },
        // The retired Result-to-Expr reification (2026-10-13): Model C deleted its only production
        // caller, the counted-argument wrapper CountedArgAlgorithm (with its multi-root
        // ResultsToExprBundle), so the C# Evaluator.ResultToExpr — with ResultToExprLeaf,
        // ResultToExprFrame, IsEmptySequenceChain and the run-scoped counter
        // EvaluationObservations.ResultToExprStructureExpansionCount with its recorder
        // RecordResultToExprStructureExpansion — had test callers only, and the Lean resultToExpr
        // (with isEmptySequenceChain) one CoreTests fixture; all are retired, as is the uncalled
        // pre-K1-08 Lean lookupPropDefExportedAny? (both definitions). The scan is
        // case-insensitive, so each name covers its C# and Lean spelling (and the deleted Lean
        // countedArgAlgorithm). The dated entry in the git history of SEMANTIC-ALIGNMENT.md keeps
        // the record.
        {
            @"(?<![\w?])(?:ResultToExpr(?:Leaf|Frame|StructureExpansionCount)?|RecordResultToExprStructureExpansion|"
            + @"ResultsToExprBundle|IsEmptySequenceChain|CountedArgAlgorithm|lookupPropDefExportedAny\??)(?![\w?])",
            "the Result-to-Expr reification retired on 2026-10-13 (ResultToExpr / resultToExpr with its helpers and work counter), the uncalled lookupPropDefExportedAny?, or the deleted counted-argument wrapper"
        },
        // B3-5★ (November 2026) deleted the resolver's processing order: every inferred signature is selected before the
        // rewrite. The dated entry in the git history of SEMANTIC-ALIGNMENT.md keeps the record.
        {
            @"(?<![\w.])(?:PropertyLoop|EnsureOnDemand|ProcessedFormOnDemand|DemandDepthBudget|SiblingOrderLookup|SettleSoftCycleConsumers|"
            + @"PropertyProcessingOrderTests|CollectSiblingDependencyIndices|OwnedMemberSibling|OpenedSiblingProvider|PendingProperties)(?!\w)",
            "the implicit-argument processing order B3-5★ deleted (signatures are selected before the rewrite)"
        },
        // Eager `and` / `or` (superseded 2026-11-22, issue #202): `and` and `or` short-circuit — the
        // right operand is evaluated only when the left one does not decide the result. Only `xor`
        // and comparison chains still evaluate every operand, so the shapes matched are the old
        // claims about the logical operators as a group: both operands evaluated before the
        // operator applies, no short circuit, and `and` being unable to guard a calculation.
        {
            @"both (?:logical )?operands (?:of `and`, `or`, and `xor` )?(?:are|were) (?:always )?evaluated(?: left to right)?(?: before the operator|, so `and`)|"
            + @"logical operators have no short circuit|`and` (?:cannot|does not) protect a calculation",
            "eager `and`/`or` (superseded 2026-11-22 by the short circuit; only `xor` and comparison chains evaluate every operand)"
        },
        // A reduction completes its initial value, then each step from left to right.
        {
            @"\b(?:lazy\s+`?reduce`?|\bdeferred\s+(?:fold|accumulator)|accumulators?\s+(?:are\s+)?evaluated\s+on\s+demand)\b|"
            + @"\b(?:demands?|evaluates?)\s+only\s+(?:its|the)\s+last\s+step\b|"
            + @"(?<![\w?])(?:evalSequenceReduceStepCounted(?:Async)?|reduceInitialDescriptor|NeedSuspension\.applied)(?![\w?])",
            "superseded lazy accumulator rule"
        },
        // Per-owner merge of meeting names (superseded 2026-11-23, finding lifting-signatures-fe3-sharing-breaks-on-meeting-names):
        // an owner whose own capture or reused enclosing binding names a lifted capture keeps its own order as its head over
        // the shared tail WITHOUT the colliding names, excluded once per (tail, collision set). No current text says such an
        // owner materializes or merges its signature per owner, and the per-owner merge and its yes/no forwarding test are gone.
        {
            @"(?<!\w)(?:MergeOwnerSignature|TailMeetsForwardable)(?!\w)|\bmerged\s+per\s+owner\b|"
            + @"\bmaterializ(?:es|ed?)\s+its\s+(?:merged\s+order|signature\s+exactly\s+as\s+before)\b",
            "per-owner merge of meeting-name signatures (superseded 2026-11-23 by the owner's head over the shared tail without its collisions)"
        },
        { @"\b(?:LazyList\.discover|TrySnapshotValue|selectPositionsWith|materializedBuiltin|PositionListCell|HasLazyLists)\b", "retired ordinary position machinery" },
        // Every materialization re-walking a spliced completed module (superseded 2026-11-24, C#-only work sharing):
        // a branch that splices a module an earlier operation completed takes the exact view's published facts (gate
        // height, load-check verdict, admission unit, free reference names) and the completing operation's resolved
        // signatures. No current text says such a module's re-gates, measure and signature analysis stay per
        // materialization, or that signature analysis still enters it.
        {
            @"\bspliced completed module's re-gates\b|\bre-gates, measure and signature analysis\b|\bsignature analysis still enters the module\b",
            "every deferred materialization re-walking a spliced completed module (superseded 2026-11-24 by completed module views)"
        },
        // Completed declaration-only modules have an empty output requirement, and exposure composes their census.
        {
            @"\bshared-body census of the composed body\b.{0,80}\b330 bytes per module member\b",
            "per-selection full exposure census of the wide completed-module splice (superseded 2026-11-25 by census units)"
        },
        { @"\b(?:an unsettled `filter`|when the run read some list too little)\b", "passive observation of unfinished ordinary data" },
        // A long reduction uses the ordinary callback dispatcher in one loop.
        {
            @"(?<!\w)(?:FoldContinuationStack|FoldTrampoline|EnterFoldContinuation|EvalNeedCallbackSupply)(?!\w)|\bfold\s+continuation\s+threads?\b",
            "retired suspension machinery for reduce"
        },
        // Ledger R-1, the `open` route (2026-11-26): the admitted access of an `open`-PROVIDED local-only member is
        // an input read of a retained cell, recorded where the selection is consumed (an `open` TARGET's path step
        // stayed unrecorded until the open-target rule below).
        {
            @"\bopen`?-provided\s+(?:local-only\s+)?(?:name|member)\b[^.;]{0,120}\b(?:is|are)\s+not\s+(?:recorded|noted)\b",
            "an open-provided member's access as unrecorded on a retained cell (before the open route was recorded, 2026-11-26)"
        },
        // Ledger R-1, the `open`-target rule (owner decision 2026-11-29, Option C): every admitted local-only step of
        // every target of every level a consumed selection through the opens consulted is an input read of a retained
        // cell, recorded at the consumption before the provided member. So no current text says that an `open`
        // target's path step is unrecorded, or names the closed open-target qualification.
        {
            @"\bopen`?[- ]target(?:'s)?\b[^.;]{0,120}\b(?:is|are)\s+not\s+(?:recorded|noted)\b|\bopen-target\s+qualification\b",
            "an `open` target's admitted path step unrecorded on a retained cell (the open-target qualification, closed 2026-11-29 by the open-target rule)"
        },
        // The elaborated tree is gated too (2026-11-26): elaboration deepens a tree in proportion to its input, so the
        // front end judges every tree it publishes with the elaboration gate; no margin of the ceiling absorbs the growth.
        {
            @"\bgrowth\b[^.;]{0,120}\babsorbed\b",
            "elaboration depth growth absorbed by the structural ceiling's margin instead of gated (superseded 2026-11-26)"
        },
        // Returned callables across detached reads (2026-11-27): an exported evaluation is detached from its ENCLOSING
        // CALLS, the activations of its binding's declaring chain, not from every activation that exists when it starts,
        // so no current text says that every earlier activation is detached in it.
        {
            @"\bevery\s+activation\s+recorded\s+before\s+(?:the|an?|that)\s+(?:exported\s+)?evaluation\s+started\s+is\s+detached\b|\bdetached\s+from\s+every\s+activation\s+that\s+exists\b|\breads\s+no\s+input\s+of\s+an\s+activation\s+that\s+existed\s+when\b",
            "an exported evaluation detached from every activation that exists when it starts (superseded 2026-11-27 by its enclosing calls)"
        },
        // The stratified structure of an `open` target has no length limit (2026-11-27): an admitted acyclic chain of
        // any length opens its target, and only a reference reached twice on the walk's current chain is the alias
        // cycle, so no current text calls the walk fuel-bounded or a long chain the alias cycle.
        {
            @"(?:\bopen\b[^.;\r\n]{0,90}\bfuel-bounded\s+walk\b|\bchain\s+longer\s+than\s+.{0,30}\bOpenStructureFuel\b[^.;\r\n]{0,45}\balias\s+cycle\b)",
            "an open target's structure walk with a fixed fuel that reports a long chain as an alias cycle (superseded 2026-11-27)"
        },
        // Collecting bindings inside clause-family patterns (Q-47, decided 2026-11-27): a clause family has one fixed
        // call arity and collects inside a list or sequence pattern of an argument; only a collector directly among
        // a family's call arguments is invalid. So no current text says that a clause binder never collects, that
        // clauses cannot collect at all, or that a collecting pattern is valid in an ordinary definition only.
        {
            @"\bcollecting\s+bindings\s+are\s+only\s+supported\s+in\s+ordinary\s+explicit\s+parameter\s+lists\b|\bclause\s+binders?\s+(?:never|cannot)\s+collects?\b|\bclauses\s+cannot\s+collect\b|\bvalid\s+only\s+in\s+(?:an\s+)?ordinary\s+definitions?\b[^.;\r\n]{0,80}\b(?:clause\s+famil|conditional\s+algorithm)",
            "collecting bindings refused everywhere in a clause family (superseded 2026-11-27 by Q-47: only a collector directly among a family's call arguments is invalid)"
        },
        // The reachability warning after a catch-all (Q-49): a clause written after an unconditional catch-all of its
        // family is accepted, kept and reported with the `UnreachableClauseAfterCatchAll` warning. So no current text
        // says that no reachability check exists, that only duplicates are diagnosed, or that such a clause is simply
        // accepted and never used.
        {
            @"\bdoes\s+not\s+check\s+whether\s+a\s+clause\s+can\s+ever\s+be\s+chosen\b|\bno\s+(?:other\s+)?reachability\s+(?:check|analysis|diagnostic)\s+exists\b|\bclause\s+after\s+a\s+catch-all\s+is\s+accepted\s+and\s+never\s+used\b|\bonly\s+structural\s+duplicates\s+are\s+diagnosed\b",
            "a clause after a catch-all receiving no diagnostic (superseded by Q-49: it gets the `UnreachableClauseAfterCatchAll` warning)"
        },
        // The deconstruction count warning (VAR-06, issue #157, owner decision of 2026-12-16, Option C): an assignment
        // whose written right-hand side proves a count mismatch is warned about, read or not. So no current text says
        // that the reachability warning is the only one, or that an unused mismatch is always silent.
        {
            @"\bKatLang(?:['’]s|\s+reports)\s+(?:the\s+)?(?:one|only)\s+(?:Q-49\s+)?warning\b(?!\s+(?:per|for)\b)|\bthe\s+(?:one|only)\s+(?:warning\s+)?KatLang\s+reports\b|\bunused\s+(?:mismatched\s+|invalid\s+)?deconstruction\s+is\s+(?:always\s+)?silent\b|\bcount\s+mismatch\s+is\s+reported\s+only\s+when\b",
            "one KatLang warning, or an unused count mismatch that is always silent (superseded by the owner decision of 2026-12-16, Option C: the front end warns about a mismatch the written right-hand side proves)"
        },
        // The explicitly empty parameter list (Q-46, decided 2026-11-28): a written parameter list is complete and may
        // be empty, and a single `F() = body` declares an ordinary algorithm with zero parameters. So no current text
        // says that a written list is never empty, that `F()` is no clause head or an empty head a parse error, that
        // a clause head needs a pattern, or that a definition written with empty parentheses is an error.
        {
            @"\bwritten\s+parameter\s+list\s+is\s+never\s+empty\b|\bF\(\)`?\s+is\s+not\s+a\s+clause\s+head\b|\bempty\s+head\b[^.;\r\n]{0,30}\bis\s+a\s+parse\s+error\b|\bclause\s+head\s+needs\s+a\s+pattern\b|`\w+\(\)\s*=\s*1`\s+is\s+(?:malformed|an\s+error)\b",
            "an empty written parameter list refused (superseded 2026-11-28 by Q-46: `F() = body` declares an ordinary algorithm with zero parameters)"
        },
        // THE OFF-CHAIN GAP (superseded 2026-11-29, owner decision on exposure check sites, option C; C# classification
        // only): a settlement that found an owner on no level of its site's chain records it and answers only a site it
        // holds from, and no lookup switches off component equations or path parts for a resolution. So no current text
        // says that such a settlement answers its exact key only, that the gap or the terminal awaits the owner, or that
        // the resolution-wide gate is in force.
        {
            @"\bexact\s+key\s+only\s+\(THE\s+OFF-CHAIN\s+GAP\)|\bTHE\s+OFF-CHAIN\s+GAP\s+is\s+the\s+owner's\s+decision\b|\buntil\s+the\s+owner\s+decides\s+THE\s+OFF-CHAIN\s+GAP\b|\bOFF-CHAIN\s+TERMINAL\s+\([^)]*\):\s+NOT\s+REPAIRED\b|\bSawOffChainLookup`?\s+disables\b",
            "the off-chain gap's exact-key reuse from every site and its resolution-wide gate (superseded 2026-11-29 by check-site settlement and absence records)"
        },
        { UnconditionalDotFallback, "a stored fallback charged on every possible structural miss (RES-08)" },
        // THE EXPOSURE JUDGMENT (Q-59, owner decision of 2026-12-01): Lean specifies the classification of elaborated
        // source exactly (`deriveExposure`), and the C# front end must publish the same one; both evaluators still enforce
        // the metadata they receive. So no current text says that Lean takes the classification only as an input, that
        // exposure classification has no Lean specification, that Lean trusts the resolver, or that Q-59 is still open.
        {
            @"\bLean\s+takes\s+(?:the|this|exposure|its)\s+classification\s+as\s+(?:an\s+)?input\b|\bexposure\s+classification\s+has\s+no\s+Lean\s+specification\b|\bLean\s+trusts\s+the\s+C#\s+`?PropertyExposureResolver\b|\bQ-59\s+(?:stays|is\s+still|remains)\s+open\b",
            "exposure classified by the C# front end alone, Lean taking it as input (superseded 2026-12-01 by Q-59: the exposure judgment specifies it)"
        },
        // THE LOOP-NESTING LIMIT (Q-39, owner decision of 2026-11-28; C#-only host resource policy): each loop that has
        // started running and has yet to finish counts once toward `EvaluationLimits.MaxLoopNesting`, on every route. So
        // no current text says that the async twin route has no separate limit on loop nesting, that such a limit is
        // undecided or an open owner decision, or that unbounded nesting can exhaust memory there.
        {
            @"\bno\s+separate\s+(?:limit\s+on\s+loop\s+nesting|loop-nesting\s+limit)\b|\b(?:loop-)?nesting\s+limit\s+(?:remains|is)\s+undecided\b|\blimit\s+on\s+loop\s+nesting\s+is\s+an\s+open\s+owner\s+decision\b|\bloop-nesting\s+limit\b[^.;\r\n]{0,120}\bis\s+not\s+decided\s+here\b|\bunbounded\s+nesting\s+can\s+exhaust\s+memory\b",
            "loop nesting described as unbounded on the async twin route (superseded 2026-11-28 by Q-39: MaxLoopNesting bounds the loops running at once)"
        },
        // THE HOST-ATOM PROJECTION IS A REQUEST (Q-40, recorded 2026-11-30; C#-only host policy): a successful
        // evaluation stays a success whatever its value flattens to, and the flat numeric list is built only by
        // `RunResult.Success.TryGetHostAtoms`. So no current text names the removed eager member, says that a result
        // shares its atoms, describes the engine's projection as eager, or says that the projection bound fails a run.
        {
            @"\bRunResult\.Success\.Atoms\b|\bshar(?:es|ing)\b[^.;\r\n]{0,60}\bvalue,\s+atoms\b|\beager(?:ly)?\b[^.;\r\n]{0,40}\bhost-atom\s+projection\b|\bprojection\b[^.;\r\n]{0,80}\bproduces\s+an\s+evaluation\s+failure\s+instead\s+of\s+a\s+success\b|\bfail(?:s|ing)?\s+a\s+successful(?:ly\s+evaluated)?\s+run\s+on\s+(?:its|the)\s+host-atom\s+projection\b",
            "an eagerly built atom list on a success, or a run failed by its host-atom projection (superseded by Q-40: the projection is requested with RunResult.Success.TryGetHostAtoms)"
        },
        // THE AUTHORITY OF LEAN'S FRONT-END HELPERS (Q-35, owner decision of 2026-11-30): owner selection and clause grouping
        // are normative, promotion is a partial executable reference model, and clause grouping is compared directly with the
        // parser's own grouping call (ledger FD-11). So no current text says that clause grouping is compared with nothing or
        // has no conformance check, that the helpers' status is an open sketch question, or that Lean's promotion probe
        // conflates an unknown open head with the probed name's absence (the failure propagates with its open context).
        {
            @"\b(?:clause\s+grouping|elaborateClauseGroup`?)\b[^.;\r\n]{0,120}\b(?:ha(?:s|ve)\s+no\s+such\s+check|(?:is|are)\s+(?:still\s+)?compared\s+with\s+nothing)\b|\bsketch-status\s+question\s+remains\s+open\b|\bconflates\s+an\s+unknown\s+open\s+head\b",
            "Lean's front-end helpers as uncompared sketches of open status (superseded by Q-35: owner selection and clause grouping normative and compared, promotion a partial reference model)"
        },
        // DETACHMENT FROM ORDINARY SOURCE (evidence of 2026-12-02, no owner decision; ledger R-1): exposure is a static
        // classification, and a callable that an enclosing call returned can lead an exported evaluation back to that call's
        // inputs through a retained runtime-alias cell. The tracked replay `docs/design/experiments/receiver-head/` refuses
        // programs whose classification Lean's exposure judgment derives too (WC1, WC4). So no current text says that a
        // correctly exported body reads none of the refused inputs, or that such a refusal proves the classification wrong.
        {
            @"\bcorrectly\s+`?Exported`?\s+body\s+reads\s+none\s+of\s+the\s+refused\s+inputs\b|\bstarts\s+failing\s+with\s+one\s+of\s+these\s+refusals,\s+the\s+classification\s+is\s+wrong\b"
            + @"|\bonly a mis-exposed tree is affected\b|\bobservable only for misclassified and host-built trees\b"
            + @"|\bnever weaken an exposure refusal\s+—\s+fix the classification\b|\ba correctly classified program is unaffected\b",
            "detachment neutral for every correctly classified program, each refusal proving the classification wrong (corrected 2026-12-02: the receiver-head replay's WC1 and WC4 are refused with classifications Lean's exposure judgment derives too)"
        },
        // PLAN-ROUTE FAILURES ARE NOT RETAINED (owner decision of 2026-12-04, Lean `routeOf_fresh`): only a successful
        // classification establishes a plan's route; a failure is returned to the operation that classified, with that
        // attempt's full context, and a later route-dependent operation classifies again. So no current text says that a
        // route failure is retained, published or the plan's (rather than that operation's) failure, or that C# retains
        // one. Narrow on purpose: a runtime alias's binding cell still retains its projection failure.
        {
            @"\bfirst\s+writer\s+wins;\s+a\s+failure\s+is\s+retained\b|\broute\s+failure\s+is\s+retained\b|\broute\s+failure\s+(?:\([^)]*\)\s+)?is\s+the\s+plan's\s+failure\b|\babsence;\s+C#\s+retains\s+it\b",
            "a plan's route failure retained as the plan's failure, first writer wins (superseded by the owner decision of 2026-12-04: only a successful classification is published)"
        },
        // THE `.Algorithm` ROUTE CHECK RECORDS NOTHING (owner decision of 2026-12-04, ledger R-1; Lean
        // `algorithmIntrinsicRoute`): deciding whether an argumentless `.Algorithm` edge denotes a declared member or the
        // intrinsic records nothing on a retained cell; the member is recorded where it is consumed. So no current text
        // says that this route check (fact, decision, classification) records or notes the selected member.
        {
            @"\.Algorithm`?\s+route\s+(?:fact|check|decision|classification|test)\s+(?:itself\s+)?(?:records|notes)\s+(?:the\s+)?(?:selected\s+|admitted\s+|declared\s+)?member\b",
            "the `.Algorithm` route check recording the selected member on a retained cell (superseded by the owner decision of 2026-12-04: the member is recorded where it is consumed)"
        },
        // THE HELD MEMBER CALL (owner decision of 2026-12-05, ledger R-1 Option A; Lean `NeedPlan.calleeAlong`): every actual
        // execution of a held member call selects its member path again under the access state of that execution, in both
        // engines. So no current text says that the member route executes over (or reuses) the member its route selected,
        // names the removed `PlanRoute.Wired`, or calls the member route's second head read a Lean-only repeat.
        {
            @"\b(?:reuses|executes\s+over)\s+the\s+(?:selected\s+)?member\s+(?:its|the)\s+route\s+selected\b|\bPlanRoute\.Wired\b|\bLean-only\s+(?:head\s+)?repeat\b",
            "a held member call executing over the member its route selected, its second head read Lean-only (superseded by the owner decision of 2026-12-05: every execution selects the member again)"
        },
        // THE UNNAMED ALIAS'S REUSE REASON (owner decision of 2026-12-04, ledger R-1; Lean's former `LocalOnlyReason`): from
        // that decision until the owner decision of 2026-12-12 (option B) the refused reuse of an alias with no property of
        // its own carried a public reason of its own, set only at the refusal site; the refusal ended with option B, the
        // reason was removed from the public API on 2026-12-13 (B2) and the reason field on 2026-12-14 (the last entry
        // below). So no current text names the removed internal hint
        // `IsUnnamedAliasReuse`, says that C# marks that fallback at the refusal site for rendering, or leaves a structured
        // reason of its own to the owner.
        {
            @"\bIsUnnamedAliasReuse\b|\bmarks\s+the\s+fallback\s+at\s+the\s+refusal\s+site\s+for\s+rendering\b|\bstructured\s+reason\s+of\s+its\s+own\s+would\s+change\b",
            "the unnamed alias's reuse refusal told apart by an internal presentation hint, a structured reason left to the owner (superseded by the owner decision of 2026-12-04: a public reason, set at the refusal)"
        },
        // THE NAMED ALIAS'S REUSE REASON (owner decision of 2026-12-07, ledger R-1; Lean's former `LocalOnlyReason`): from
        // that decision until the owner decision of 2026-12-12 (option B) the refused reuse of an alias with a property of
        // its own carried a reason of its own with its actual name and declared exposure, and its message stated the failed
        // reuse; the refusal ended with option B, the reason was removed from the public API on 2026-12-13 (B2) and the
        // reason field on 2026-12-14 (the last entry below). So no current text says that such a refusal has the default
        // reason, or that its message keeps a local-only alias's local-only (access) explanation.
        {
            @"\bmessage\s+keeps\s+a\s+local-only\s+alias's\s+local-only\s+explanation\b|\bnamed\s+alias's\s+(?:reuse\s+)?refusal\s+(?:has|keeps|carries)\s+the\s+default\s+reason\b",
            "a named alias's reuse refusal with the default reason, its message an access explanation (superseded by the owner decision of 2026-12-07: a reason of its own, set at the refusal)"
        },
        // STATIC EXPOSURE AND RETURNED CALLABLES (Option K, owner decision recorded 2026-12-06; ledger R-1, Constitution
        // RES-08 and PROP-08): a declaration is classified from what it statically selects, a call result or a returned
        // `.Algorithm` value adds no requirement of its own, and an exported evaluation is refused where it actually reaches
        // an input of the enclosing invocation it detached. So no current text still asks whether static exposure, the
        // exposure judgment or a classification should account for what a returned callable leads such an evaluation to.
        {
            @"\bwhether\s+(?:the\s+|a\s+)?(?:static\s+)?(?:exposure(?:\s+judgment)?|classification)\s+should\s+account\s+for\s+(?:the\s+inputs\s+reached\s+through\s+returned\s+callables|what\s+a\s+returned\s+callable\s+leads\s+an\s+exported\s+evaluation\s+back\s+to)\b",
            "what a returned callable leads an exported evaluation back to described as an open question of static exposure (decided 2026-12-06, Option K: a call result or a returned `.Algorithm` value adds no static requirement, and the read that reaches the detached invocation's input is refused)"
        },
        // EVALUATOR BODY COUNTS (2026-12-08): the per-body proof families range over the constructors of `EvalCall`, one
        // arm of `evalStep` each, and that number changes with the evaluator (81, then 82, then 81 again since the
        // request for a cell-less argument was removed on 2026-12-12); the Lean doc comments and the ledger name the
        // declaration instead of a count. So no current text states either count of evaluator bodies or calls.
        {
            @"\bconstructor,\s+8[12]\s+in\s+all\b|\b(?:all|the)\s+8[12]\s+(?:`?EvalCall`?\s+|evaluator\s+)?(?:bodies|calls)\b",
            "a hard-coded count of evaluator bodies or calls (81 and 82 have both been stale: the per-body proofs range over every `EvalCall` constructor; cite `EvalCall` or the enumerated declaration instead of a count)"
        },
        // NUMBERS IN ALIAS TARGETS (FWD-03, owner decision of 2026-12-08, option 2): a number in a written target is its
        // stored Decimal128 representation, all 128 bits, so two representations of one value are two targets. So no
        // current text says that `1` and `1.0`, or `0` and `-0`, are one target.
        {
            @"(?<![\w.])`?(?:1`?\s+and\s+`?1\.0|-0`?\s+and\s+`?0|0`?\s+and\s+`?-0)`?\s+(?:are\s+)?one\s+(?:written\s+)?(?:alias\s+)?target\b",
            "two representations of one numeric value as one alias target (superseded by the owner decision of 2026-12-08: FWD-03 compares a number's stored Decimal128 representation, all 128 bits)"
        },
        // A LOOP STEP'S `.Algorithm` ROUTE (owner decisions of 2026-12-09, Options 2 and 1): every `.Algorithm` step leaves
        // its route, its receiver read and its member check to the first iteration, whatever its receiver. So no current
        // text says that only a runtime receiver's step waits, or that a static receiver's route is still decided at the
        // loop setup (the claim of Option 2's first build, refuted by `R = G` / `G.Algorithm(1).repeat(0)`).
        {
            @"(?:\binline\s+)?`?\.Algorithm`?\s+step\s+(?:over|with)\s+a\s+runtime\s+receiver\b|\bstatic\s+receiver's\s+route\s+(?:is\s+)?(?:still\s+)?decided\s+(?:at\s+the\s+setup|there)\b",
            "a loop step's `.Algorithm` route deferred only over a runtime receiver, a static receiver's route decided at the setup (superseded by the owner decision of 2026-12-09, Option 1: every spelling checks the member at the first iteration)"
        },
        // ONE DECLARATION, ONE WRITTEN BODY IN COMPILED PROGRAMS (owner decision of 2026-12-09, option 2): the front end
        // gives each elaboration that changes the written body of its source a declaration identity of its own, linked to
        // the written one, and the evaluator judges compiled programs like any other. So no
        // current text names the removed `ElaboratedPrograms` check or `compilerOutput` bypass, or says that the source
        // engine preserves (or C# exempts) its compiler output or rewrites under the algorithm body rule.
        {
            @"\bElaboratedPrograms\b|\bcompilerOutput\b|\bpreserves?\s+(?:its\s+own\s+)?(?:context-specific\s+)?compiler\s+(?:output|rewrites)\b|\bexempts?\s+(?:its\s+own\s+)?(?:front-end|compiler)\s+output\b",
            "the source engine's compiler output exempt from the algorithm body rule (superseded by the owner decision of 2026-12-09, option 2: each elaboration that changes a written body holds its own declaration identity, linked to the written declaration)"
        },
        // THE DUPLICATE NAME RULE (owner decision of 2026-12-10, option A-1): admission refuses a submitted program in
        // which any level declares a name twice, and no lookup judges a duplicate or chooses between two declarations of
        // a name. So no current text names the removed C# repeat-noting lookups or the parent search's `duplicated`
        // verdict, says that a child or a dot edge reports the duplicate at its lookup, or that both evaluators refuse a
        // lookup or a selection for it. Nor does it say that Lean keeps such verdicts as unreachable arms: they were
        // removed with the frozen statements over them (owner decision of 2026-12-11).
        {
            @"\bLookup(?:Member)?NotingRepeat\b|\bduplicated`?\s+verdict\s+of\b|\ba\s+child\s+reports\s+`?DuplicateProperty\b|\brefuses\s+a\s+name\s+its\s+nearest\s+declaring\s+level\s+declares\s+twice\b|\bboth\s+evaluators\s+refuse\s+(?:that\s+lookup|the\s+selection)\b|\bC#'s\s+one\s+walk\s+that\s+notes\s+the\s+duplicate\b|\bLean\s+(?:still\s+)?keeps\s+(?:one\s+in\s+|its\s+lookups'\s+verdicts\b|the\s+unreachable\s+verdict\b|the\s+duplicate\s+arms?\b)",
            "a duplicate refused by a lookup (the parent search, a dot edge or an `open` target's step) in C# or in both evaluators, or kept by Lean as an unreachable arm (superseded by the owner decision of 2026-12-10, option A-1: admission refuses a program in which any level declares a name twice, and no lookup judges a duplicate; the Lean arms were removed by the owner decision of 2026-12-11)"
        },
        // THE NEVER-PASSING READ (owner decision of 2026-12-09, Option B): a read through a statically known receiver
        // that can never pass its owner's access check is refused before the program runs. So no current text says that
        // such a read fails only when its path runs, or that the untaken-branch reader of `F.A` gives a value.
        {
            @"\ban\s+error\s+of\s+the\s+path\s+that\s+makes\s+it,\s+when\s+that\s+path\s+runs\b|\bgives\s+`Box\.R`\s+=\s+`0`",
            "a read that can never pass refused only when its path runs (superseded by the owner decision of 2026-12-09, Option B: a read through a statically known receiver whose check can never pass is refused before the program runs)"
        },
        // THE ONE DECLARATION RULE (owner decision of 2026-12-10, option B-2): one declaration identity is one written
        // declaration, compared whole at admission; a list built again with the same contents is the same declaration
        // for admission, providers and cache keys, and Lean has no token for a view of a declaration (the tokens
        // B-2 left without meaning were removed by the owner decision of 2026-12-11). So no current text keys a level by
        // the run's written storage (the `WrittenStorage` of the first candidate), says that a rebuilt list creates a
        // distinct view or that a level's lists compare by reference, or that Lean requires distinct view tokens for,
        // refuses one view token on, or reads every view token of, two lists of one declaration, or refuses one
        // declaration under two identity slots.
        {
            @"\bWrittenStorage\b|\bthe\s+run's\s+written\s+storage\b|\brebuilt\s+(?:nonempty\s+)?list\s+creates\s+a\s+distinct\s+view\b|\bcompares\s+a\s+level's\s+lists\s+by\s+reference\b|\brequires\s+distinct\s+view\s+tokens\b|\brefuses\s+one\s+view\s+token\b|\breads\s+every\s+view\s+(?:token\s+)?of\s+a\s+declaration\b|\bone\s+declaration\s+under\s+two\s+identity\s+slots\b",
            "list storage in keys, a rebuilt list as a distinct view, or view tokens of one declaration (superseded by the owner decision of 2026-12-10, option B-2: one declaration identity is one written declaration, and equal lists are that declaration; Lean's view tokens were removed by the owner decision of 2026-12-11)"
        },
        // THE RULES THE ONE DECLARATION RULE REPLACED (owner decision of 2026-12-10, option B-2): C#'s alias declaration
        // rule and algorithm body rule are removed with their classes (`AliasDeclarationTargets`,
        // `AlgorithmDeclarationBodies`, their gates), their three violations and their message builders; the one rule is
        // `WrittenDeclarations`, `PreEvaluationAstViolation.DeclarationConflict` and `Evaluator.DeclarationConflictMessage`.
        // Lean's copies of the replaced checks were removed with the frozen layers over them (owner decision of
        // 2026-12-11); the ledger's record of the retired claims names them as retired. So no current text names a
        // removed C# class, violation or message builder, and no C# documentation cites a replaced Lean check
        // (`<c>…Violation?</c>`) as the counterpart of a current one.
        {
            @"\bAliasDeclarationTargets\b|\bAlgorithmDeclarationBodies\b|\bAliasDeclarationGate\b|\bAlgorithmBodyGate\b|\bPreEvaluationAstViolation\.(?:AliasDeclarationConflict|AliasDeclarationFieldConflict|AlgorithmBodyConflict)\b|\bEvaluator\.(?:AliasDeclarationConflictMessage|AliasDeclarationFieldConflictMessage|AlgorithmBodyConflictMessage)\b|<c>(?:hostProvenance|aliasDeclaration|aliasDeclarationField|declarationIdentity|propertyIdentity|ownerView|ownerOpens|internalStep|declarationStructure|algorithmBody)Violation\?</c>",
            "a C# class, violation or message builder of the replaced alias declaration and algorithm body rules, or a replaced Lean check cited from C# (superseded by the owner decision of 2026-12-10, option B-2: the one declaration rule, `WrittenDeclarations` in C# and `declarationViolation?` in Lean)"
        },
        // THE PRE-WIRED SCOPE OF A WRITTEN BLOCK (owner decision of 2026-12-11, on the Codex review of option B-2): a
        // block a declaration writes is compared by its declaration and by the scope a host pre-wired it under, and
        // only an occurrence's own parent and its arguments are wiring; Lean's key component reads a level's declaration
        // whenever its own lists declare something, marked with a view or not. So no current text says that only "the
        // wiring (parent, arguments)" may differ, that a nested block compares by its identity alone or by its
        // declaration and never anything else, or that view 0 is what gives a level that declares nothing no component.
        {
            @"\bonly\s+the\s+wiring\s+\(parent,\s+arguments\)\s+may\s+differ\b|\ba\s+nested\s+block\s+by\s+its\s+identity\s*[.;]|\bcompared\s+by\s+their\s+declaration(?:\s+identity)?,\s+never\s+by\s+their\s+contents\b|\(view\s+0\)\s+carr(?:y|ies)\s+none\b",
            "a written block compared by its declaration alone, the parent and arguments of every block as wiring, or a component told apart by view 0 (superseded by the owner decision of 2026-12-11: a written block is compared by its declaration and the scope a host pre-wired it under, and a key component reads the declaration of a level whose own lists declare something)"
        },
        // ONE IDENTITY PER DISTINCT ELABORATION (owner decision of 2026-12-11): a front-end pass gives a changed
        // elaboration the identity of whichever earlier changed elaboration of its declaration it agrees with, eagerly
        // and for a deferred materialization alike, and finds it through an index by fingerprint. So no current text
        // says that a pass gives the identity of its first changed elaboration, that it compares with the first changed
        // one only or with at most one earlier elaboration, or that materializations share an identity only where the
        // eager passes share every agreeing pair.
        {
            @"\bidentity\s+of\s+the\s+pass's\s+first\s+changed\s+elaboration\b|\bwith\s+the\s+first\s+changed\s+(?:one|elaboration)\s+(?:of\s+its\s+declaration\s+)?only\b|\bwith\s+at\s+most\s+one\s+earlier\s+elaboration\b|\bwherever\s+the\s+eager\s+passes\s+share\s+every\s+agreeing\s+pair\b",
            "an eager pass sharing an identity only with its first changed elaboration of a declaration (superseded by the owner decision of 2026-12-11: every agreeing pair of changed elaborations shares one identity)"
        },
        // A PROVISIONAL VIEW'S CHANGED BLOCKS HOLD ELABORATION IDENTITIES (owner decision of 2026-12-11 on provisional
        // views, option (b); C# only): every program, a parsed one included, identifies what its passes elaborate inside
        // a deferred branch's body, provisionally or when it materializes, and a host's copy of a block is held to the
        // form its own identity names. So no current text says that a parsed program's materializations keep the written
        // identities or identify nothing, or that a host's unchanged copy of a block which the view elaborated otherwise
        // than the materialization is refused.
        {
            @"\bmaterializations\s+keep\s+(?:the|their)\s+written(?:\s+identit(?:y|ies)\b|\s*$)|\bneither\s+do\s+(?:its\s+materializations|the\s+passes\s+of\s+its)\b|\beven\s+an\s+unchanged\s+copy\b|\bunchanged\s+where\s+the\s+placeholder's\s+provisional\s+view\s+elaborated\b",
            "a parsed program's materializations keeping their written identities, or an unchanged copy of a block that a placeholder's provisional view changed refused (superseded by the owner decision of 2026-12-11 on provisional views, option (b): a changed block holds an elaboration identity in every elaboration of a deferred branch, and a copy is held to the form its own identity names)"
        },
        // A BLOCK THAT LOADING CHANGES HOLDS AN ELABORATION IDENTITY OF ITS OWN (owner decision of 2026-12-17, option (b);
        // C# only): a block of a provisional view that writes a `load` directive of its own is the form whose modules are
        // not loaded, so it holds an elaboration identity that the loaded form never shares, and an unchanged copy of it
        // runs. So no current text says that such a block is the exception, or that a host's copy of such a block is refused
        // whether or not the host changed it.
        {
            @"\bcopy\s+of\s+the\s+view's\s+(?:\S+\s+)?is\s+(?:still\s+)?refused\b|\bdirective\s+of\s+its\s+own\s+is\s+the\s+exception\b|\bis\s+refused,\s+changed\s+or\s+not\b|\bstill\s+refused\s+unchanged\b",
            "an unchanged copy of a view's block that writes a `load` directive of its own refused where the branch is selected (superseded by the owner decision of 2026-12-17, option (b): a block that loading changes holds an elaboration identity of its own, which the loaded form never shares)"
        },
        // A CHAIN OF `.Algorithm` LINKS NESTS ONE EVALUATION PER LINK (owner decision of 2026-12-11, option (c); C#
        // host-stack safety): since owner decision C2-1 no route decision projects, so using a chain of runtime links
        // projects each link's binding cell inside the previous link's, and the chain needs host stack in proportion to
        // its length. Chains of names and member paths keep 10,000 links on a 1 MiB stack. So no current text lists
        // `.Algorithm`-link chains among the chains that run on a 1 MiB stack, or promises 10,000 such links.
        {
            @"`?\.Algorithm`?[-\s]link\s+chains?\s+on\s+a\s+1\s+MiB\s+stack\b|\b10,000-link\s+`?\.Algorithm`?\s+chain\b",
            "a chain of `.Algorithm` links guaranteed on a 1 MiB stack at any length (superseded by the owner decision of 2026-12-11, option (c): a runtime link's projection is an evaluation nested in the previous link's, so such a chain needs host stack in proportion to its length)"
        },
        // EXPOSURE IS STATIC (owner decision of 2026-12-12, option B with B1 (ii)): exposure decides who may read a member
        // and how long its value lives, and an exported calculation inherits nothing from its reader (no need cell, no
        // value and no binding context). Detached evaluation, the read records and the reuse judgment of retained cells
        // (former ledger row R-1) are deleted. So no current text says that exposure governs or decides detachment.
        {
            @"\bexposure\s+(?:governs|decides|determines)\s+(?:only\s+)?accessibility\s+and\s+detachment\b|\baccessibility\s+and\s+detachment\s+only\b",
            "exposure deciding accessibility and detachment (superseded by the owner decision of 2026-12-12, option B with B1 (ii): exposure decides accessibility and cache scope, and an exported calculation inherits nothing from its reader)"
        },
        // A LOCAL-ONLY REFUSAL HAS NO REASON FIELD (owner decision of 2026-12-14, option (b)): the public enum
        // `LocalOnlyPropertyReason` and the property `EvalError.LocalOnlyProperty.Reason`, which held its one remaining value
        // `Exposure` on every refusal, are removed, and so is Lean's `LocalOnlyReason`, the defaulted fourth field of
        // `Error.localOnlyProperty`. The refusal's exposure, with its required names, explains it. So no current text says
        // that a `LocalOnlyProperty` error carries a reason, or names the removed member `Exposure` of either reason type.
        {
            @"\bLocalOnlyPropertyReason\.Exposure\b|\bLocalOnlyReason\.exposure\b|\bcarries\s+a\s+`?Reason`?\s+in\s+its\s+payload\b|\b(?:always\s+)?carries\s+the\s+(?:public\s+)?reason\s+`?Exposure`?",
            "a LocalOnlyProperty error that carries a reason (removed by the owner decision of 2026-12-14, option (b): the enum LocalOnlyPropertyReason, the property EvalError.LocalOnlyProperty.Reason and Lean's LocalOnlyReason are gone, and the refusal's exposure explains it)"
        },
        // EVERY FORMULA INPUT IS SELECTED BY ITS BINDING NAME (owner decision of 2026-12-16; PAR-07, FWD-02): the by-shape
        // supply, by which a formula's lone top-level collector fed a callee's differently named grouped collector, is
        // removed together with the resolver members that decided it. So no current text says that by-shape forwarding
        // reaches a grouped stream or belongs to formulas, that a stream is re-spread "by name or by shape", that a bare
        // reference may supply its collector by shape, or that the by-shape supply is the language's rule, and none names
        // a removed member. The ledger's FD-F1 and FD-F2 records describe the removed rule in the past tense.
        {
            @"\b(?:by-shape\s+forwarding|forwarding\s+by\s+shape)\s+reaches\b|\bby-shape\s+forwarding\b.{0,120}\b(?:applies|belongs)\s+to\s+formulas\s+only\b|\bby\s+name\s+or\s+by\s+shape\b|\bsupply\s+its\s+collector\s+by\s+shape\b|\bby-shape\s+supply\s+is\s+the\s+language's\s+rule\b|\b(?:TryGetSingleCollectingForwarding|CanForwardSingleCollectingStream|TryGetSingleForwardableCalleeStream|TryGetSingleTopLevelCollectingCapture)\b",
            "a formula's lone top-level collector supplying a differently named grouped collector by shape (removed by the owner decision of 2026-12-16: every formula input is selected by its binding name, PAR-07)"
        },
        // THE ARGUMENTS OF A REPEATED NAME AGREE IN ONE KIND (owner decision of 2026-12-16, Option C; NEED-04, PAT-09):
        // all the same callable identity, or all values that are equal, and a successful group binds its first
        // occurrence. So no current text states the superseded group-aware rule, its pending contributions, its
        // representative or the removed Lean check `checkAnchor`. A loop step inherits both mismatch categories.
        { SupersededRepeatedNameRules[0].Pattern, SupersededRepeatedNameRules[0].Rule },
        { SupersededRepeatedNameRules[1].Pattern, SupersededRepeatedNameRules[1].Rule },
        { SupersededRepeatedNameRules[2].Pattern, SupersededRepeatedNameRules[2].Rule },
        { SupersededRepeatedNameRules[3].Pattern, SupersededRepeatedNameRules[3].Rule },
        { SupersededRepeatedNameRules[4].Pattern, SupersededRepeatedNameRules[4].Rule },
        // BOTH SORTS ARE STABLE (owner decision of 2026-12-16, Option B; COLL-06): `orderDesc` keeps equal numbers in
        // input order, as `order` does. So no current text calls it the reverse of `order`, reverses the ascending
        // sort in Lean or names the owner `SortStable`, which no longer exists.
        { SupersededDescendingOrder, "`orderDesc` as the exact reverse of `order`, ties included (superseded by the owner decision of 2026-12-16, Option B: a stable descending sort, COLL-06)" },
    };

    private const string SupersededDescendingOrder =
        @"\borderDesc(?:`|</c>)?\s+(?:is\s+)?(?:its|the)\s+(?:exact\s+)?reverse\b|\borderDesc(?:`|</c>)?\s+reverses\b|\bsortIntsDesc(?:`|</c>)?:?\s+(?:is\s+)?(?:(?:as\s+)?its|the)\s+reverse\b|\bdescending\s+reverses\s+those\s+groups\b|\breverse\s+of\s+the\s+stable\s+ascending\b|\(sortIntsAsc\s+\w+\)\.reverse\b|\bSortStable\b";

    /// <summary>
    /// The shape above matches the sentences the rules, the model and the evaluator's notes held while <c>orderDesc</c>
    /// reversed <c>order</c>, and none of the sentences that replaced them.
    /// </summary>
    [Theory]
    [InlineData("`order` is a STABLE sort and `orderDesc` its reverse (Lean `sortIntsAsc`/`sortIntsDesc`).", true)]
    [InlineData("`order` is stable and keeps every input representative, `orderDesc` its exact reverse.", true)]
    [InlineData("`orderDesc` is the reverse of that stable ascending order.", true)]
    [InlineData("`orderDesc` reverses the complete result of `order`, including ties.", true)]
    [InlineData("// Lean `sortIntsDesc`: the reverse of the stable ascending order.", true)]
    [InlineData("  (sortIntsAsc xs).reverse", true)]
    [InlineData("under `Decimal128.CompareTo` (`Evaluator.SortStable`)", true)]
    [InlineData("`order` sorts ascending and `orderDesc` descending, both STABLE: equal numbers keep their input order in either direction.", false)]
    [InlineData("Equal items keep their input order in this direction too, which reversing `sortIntsAsc` would not.", false)]
    [InlineData("For <c>orderDesc</c> that index is mirrored, which reverses the order of the buckets.", false)]
    public void SupersededDescendingOrder_MatchesTheSentencesItWasWrittenFor(string sentence, bool stale)
        => Assert.Equal(stale, Regex.IsMatch(sentence, SupersededDescendingOrder, RegexOptions.IgnoreCase | RegexOptions.CultureInvariant));

    /// <summary>
    /// The shapes of the repeated-name rule that Option C superseded (owner decision of 2026-12-16). Under that rule a
    /// definition beside a plain value was compared through its computed value.
    /// </summary>
    private static readonly (string Pattern, string Rule)[] SupersededRepeatedNameRules =
    [
        (
            @"\brepeated\s+names?\s+(?:are|is)\s+group-aware\b",
            "the group-aware repeated-name rule (superseded 2026-12-16 by Option C: all the same callable, or all equal values)"),
        (
            @"\bfirst\s+callable-bearing\s+(?:original\s+)?contribution(?:\s+when\s+the\s+group\s+has\s+one)?,?\s+otherwise\b",
            "a repeated name binding its first callable-bearing contribution before an earlier value (superseded 2026-12-16 by Option C: the group's first occurrence)"),
        (
            @"\bpending\s+(?:callable-bearing\s+)?contributions?\b|\bpending\s+callable\s+VALUEs?\b|\bwaits?\s+as\s+a\s+pending\s+obligation\b",
            "a callable-bearing occurrence of a repeated name waiting for a value to be compared with (superseded 2026-12-16 by Option C: a callable is never compared with a value)"),
        (
            @"\bcheckAnchor\b",
            "the removed Lean check of a callable-bearing occurrence's value against the group's value (Option C, 2026-12-16)"),
        (
            @"\ba\s+repeated-name\s+conflict\s+(?:is\s+)?(?:the\s+ordinary\s+)?`?(?:BadArity|ArityMismatch)\b",
            "classifying every repeated-name conflict as an arity error (NEED-04 and LOOP-02 reserve it for unequal counted values)"),
    ];

    /// <summary>
    /// What the Constitution and its law index must not state about repeated names: the superseded shapes above, and
    /// the split between an approved change and the evaluator's behavior that NEED-04 and the index carried between
    /// the decision and its implementation.
    /// </summary>
    public static TheoryData<string, string> SupersededRepeatedNameShapesOfTheConstitution()
    {
        var shapes = new TheoryData<string, string>();
        foreach (var (pattern, rule) in SupersededRepeatedNameRules)
            shapes.Add(pattern, rule);
        shapes.Add(
            @"\bapproved\s+change\s+awaiting\s+implementation\b|\bcurrent\s+evaluator\s+behavior\b",
            "the temporary split of NEED-04 into an approved change and the evaluator's behavior (recorded with the decision of 2026-12-16, replaced by one current rule when Lean and C# implemented it)");
        return shapes;
    }

    /// <summary>
    /// The Constitution and its law index state ONE current repeated-name rule. The stale-shape theory below does not
    /// read them, and the structural checks of <c>ConstitutionConsistencyTests</c> do not read wording. The dated
    /// records (the review log, the decision lineages, the registry) narrate the superseded rule on purpose and are
    /// not scanned.
    /// </summary>
    [Theory]
    [MemberData(nameof(SupersededRepeatedNameShapesOfTheConstitution))]
    public void Constitution_StatesOneCurrentRepeatedNameRule(string pattern, string supersededRule)
    {
        var regex = new Regex(pattern, RegexOptions.IgnoreCase | RegexOptions.CultureInvariant);
        var root = RepoRoot.Find();
        var hits = new List<string>();
        foreach (var relativePath in new[] { "docs/constitution/constitution.md", "docs/constitution/constitution-summary.md" })
        {
            var lines = File.ReadAllText(Path.Combine(root, relativePath)).ReplaceLineEndings("\n").Split('\n');
            Assert.True(lines.Length > 100, $"{relativePath} holds only {lines.Length} lines.");
            for (var index = 0; index < lines.Length; index++)
            {
                if (regex.Match(lines[index]) is { Success: true } match)
                    hits.Add($"{relativePath}:{index + 1}: '{match.Value}'");
            }
        }

        Assert.True(
            hits.Count == 0,
            $"The Constitution states a superseded repeated-name rule ({supersededRule}):\n" + string.Join("\n", hits));
    }

    /// <summary>
    /// The shapes above match the text they were written for: the sentences NEED-04, the language rules and the
    /// binder's notes held before Option C, and none of the sentences that replaced them.
    /// </summary>
    [Theory]
    [InlineData(0, "**Repeated names are group-aware.** Every occurrence of a repeated name is an inspecting pattern.", true)]
    [InlineData(0, "REPEATED NAMES AGREE IN ONE KIND (Option C, owner decision of 2026-12-16).", false)]
    [InlineData(1, "The binding is the first callable-bearing original contribution when the group has one, otherwise the first value-only one.", true)]
    [InlineData(1, "A repeated name binds one complete original contribution: its first callable-bearing contribution, otherwise its first value-only one.", true)]
    [InlineData(1, "A callable-bearing first occurrence demands no VALUE.", false)]
    [InlineData(2, "Without an anchor the contribution becomes pending: the pending contributions are demanded in occurrence order.", true)]
    [InlineData(2, "The first value-only occurrence's VALUE is demanded before the earlier pending callable VALUEs.", true)]
    [InlineData(2, "A classification failure is pending until the route is read.", false)]
    [InlineData(3, "A value-only occurrence and `checkAnchor` read `capabilities.whole`.", true)]
    [InlineData(3, "The fuzz runner's CheckAnchors compares anchor findings.", false)]
    [InlineData(4, "a repeated-name conflict the ordinary `BadArity`, a wrong structural kind `TypeMismatch`.", true)]
    [InlineData(4, "In a user step, unequal counted values for one repeated name give `BadArity` (public `ArityMismatch`).", false)]
    public void SupersededRepeatedNameShapes_MatchTheSentencesTheyWereWrittenFor(int shape, string sentence, bool stale)
    {
        var regex = new Regex(SupersededRepeatedNameRules[shape].Pattern, RegexOptions.IgnoreCase | RegexOptions.CultureInvariant);
        Assert.Equal(stale, regex.IsMatch(sentence));
    }

    // Keep each wrong outcome with its example. In VAR-06 the nearby Id(1) really does give
    // ArityMismatch, and a plain binder can ignore the very list a pattern must construct.
    private static readonly Dictionary<string, string> SupersededCollectionClaims = new()
    {
        ["CALL-03"] = @"nonempty fold whose steps never reach the start never demands\b|"
            + @"reduce\(\[1, 2\], Pick, 1 / 0\) (?:is|gives|returns) 2\b",
        ["VAR-06"] = @"x, y = \[1 / 0\] / 7 (?:is|returns) 7 with (?:the|a) (?:DeconstructionCountMismatch )?warning\b|"
            + @"x, y = \[1 / 0\] / (?:x|7 [^=]{0,180}with the final row x it) (?:is|raises) ArityMismatch\b",
        ["HO-02"] = @"map\(\[1, 2\], Only\), Only ⇒ S\[L\[3, 4\], 1\]|the bare Only takes the first tick\b",
        ["HO-03"] = CallbackRewrite,
        ["LOOP-07"] = OneRoundRewrite,
        ["PAT-07"] = @"P\((?:\[a\]|0)\) = 1 / P\(x\) = 2 / P\(\[1 / 0(?:, 2)?\]\) (?:is|gives?|returns?) 2\b|"
            + @"literal rejects the list by kind without reading it\b",
        ["PAT-08"] = @"P\(\[a, b\]\) = [ab] / P\(\[1 / 0(?:, 2)?\]\) (?:is|gives?|returns?|raises?) (?:2|ArityMismatch)\b|"
            + @"list pattern is strict in its argument's VALUE, not in its elements\b",
        ["RUN-03"] = @"F\(x\) = \[x\]\.map\(F\).{0,120}F\(1\)\.count (?:is|gives|returns) 1\b",
        ["RUN-08"] = @"a, b = \[trace\(1\), 1 / 0\] / a (?:is|gives|returns) 1\b|a list right-hand side keeps its positions\b|"
            + @"a list pattern reading its kind and cardinality and a field only when it inspects one\b|or demanded fold step\b",
    };

    // A wrapped sentence and the fence between a program and its outcome are both whitespace.
    private static Match FindCollectionClaim(string text, string pattern)
        => Regex.Match(Regex.Replace(text.Replace("`", ""), @"\s+", " "), pattern, RegexOptions.IgnoreCase | RegexOptions.CultureInvariant);

    [Fact]
    public void Constitution_CollectionExamplesRespectConstructionAndCallbackOrder()
    {
        const string file = "docs/constitution/constitution.md";
        var document = ConstitutionDocument.Read(file, File.ReadAllText(Path.Combine(RepoRoot.Find(), file)));
        foreach (var (id, pattern) in SupersededCollectionClaims)
        {
            var law = document.LawsById[id];
            Assert.False(law.IsRetired, $"Review the collection example check for retired law {id}.");
            var body = string.Join("\n", Enumerable.Range(law.BodyStart, law.BodyEnd - law.BodyStart).Select(i => document.Text[i]));
            var match = FindCollectionClaim(body, pattern);
            Assert.False(match.Success, $"{file} {id} repeats a superseded claim: '{match.Value}'");
        }
    }

    [Theory]
    [InlineData("CALL-03", "A nonempty fold whose steps never reach the start\nnever demands it.", true)]
    [InlineData("CALL-03", "`reduce([1, 2], Pick, 1 / 0)` returns `2`.", true)]
    [InlineData("CALL-03", "`reduce([1, 2], Pick, 1 / 0)` raises `DivisionByZero` before any reducer call.", false)]
    [InlineData("VAR-06", "`x, y = [1 / 0]` / `7` is `7` with the warning", true)]
    [InlineData("VAR-06", "`x, y = [1 / 0]` / `x` raises `ArityMismatch`.", true)]
    [InlineData("VAR-06", "`x, y = [1 / 0]` / `7` is `7`. With the final row `x` it is `ArityMismatch`.", true)]
    [InlineData("VAR-06", "`x, y = [1 / 0]` / `7` is `7` without a warning. `x, y = Id(1)` / `7` is `7`. With the final row `x` it is `ArityMismatch`.", false)]
    [InlineData("HO-02", "map([1, 2], Only), Only\n```\n⇒ `S[L[3, 4], 1]`", true)]
    [InlineData("HO-02", "map([1, 2], Only), Only\n```\n⇒ `S[L[2, 3], 3]`", false)]
    [InlineData("HO-03", "`reduce([a, b], R, i)` has the same result value as `R(b, R(a, i))`.", true)]
    [InlineData("HO-03", "`map(L, F)` is `[F(L[0]), F(L[1]), …]`.", true)]
    [InlineData("HO-03", "`map(L, F)` is `[3, 4]`, while `[F(L[0]), F(L[1])]` is `[1, 2]`.", false)]
    [InlineData("LOOP-07", "They give the same value and emitted count, whatever the step's head.", true)]
    [InlineData("LOOP-07", "One `repeat` iteration equals the direct call in value and count.", true)]
    [InlineData("LOOP-07", "One round uses the direct call's binding and dispatch rules.", false)]
    [InlineData("PAT-07", "`P([a]) = 1` / `P(x) = 2` /\n`P([1 / 0, 2])` gives `2`.", true)]
    [InlineData("PAT-07", "`P(0) = 1` / `P(x) = 2` / `P([1 / 0])` gives `2`.", true)]
    [InlineData("PAT-07", "`P(x) = 2` / `P([1 / 0])` gives `2`.", false)]
    [InlineData("PAT-08", "`P([a, b]) = b` / `P([1 / 0, 2])` is `2`.", true)]
    [InlineData("PAT-08", "`P([a, b]) = a` / `P([1 / 0])` is `ArityMismatch`.", true)]
    [InlineData("PAT-08", "`P([a, b]) = a` / `P([1 / 0])` is `DivisionByZero`.", false)]
    [InlineData("RUN-03", "With `F(x) = [x].map(F)`, `F(1).count` is `1`.", true)]
    [InlineData("RUN-03", "With `F(x) = [x].map(F)`, `F(1).count` reaches `EvaluationDepthExceeded`.", false)]
    [InlineData("RUN-08", "`a, b = [trace(1), 1 / 0]` / `a` is `1` with `[trace(1)]`.", true)]
    [InlineData("RUN-08", "a list pattern reading its kind and cardinality and a field only when it inspects one", true)]
    [InlineData("RUN-08", "one callback invocation per reached map or filter input or demanded fold step", true)]
    [InlineData("RUN-08", "`a, b = [trace(1), 1 / 0]` / `a` raises `DivisionByZero` after one trace.", false)]
    public void SupersededCollectionClaims_DistinguishOutcomes(string id, string text, bool stale)
        => Assert.Equal(stale, FindCollectionClaim(text, SupersededCollectionClaims[id]).Success);

    private const string WaitingListPosition = @"\ban ordinary position in \[xs\] waits until it is read\b";

    [Theory]
    [MemberData(nameof(LanguageSpecArtifactsGeneratorPromptTests.PromptFilePaths), MemberType = typeof(LanguageSpecArtifactsGeneratorPromptTests))]
    public void GeneratorGuidance_DoesNotDeferOrdinaryListPositions(string relativePath)
    {
        var text = File.ReadAllText(Path.Combine(RepoRoot.Find(), relativePath));
        var match = FindCollectionClaim(text, WaitingListPosition);
        Assert.False(match.Success, $"{relativePath} repeats a superseded claim: '{match.Value}'");
    }

    [Theory]
    [InlineData("An ordinary position in `[xs]` waits\nuntil it is read.", true)]
    [InlineData("Evaluating either `[xs]` or `[xs*]` reads the whole collector.", false)]
    [InlineData("An ordinary argument waits until it is read. `Ignore(x) = 7` / `Ignore([1 / 0])` returns `7`.", false)]
    public void WaitingListPosition_DistinguishesArgumentsFromElements(string text, bool stale)
        => Assert.Equal(stale, FindCollectionClaim(text, WaitingListPosition).Success);

    [Fact]
    public void Constitution_DoesNotChargeEveryDotFallback()
    {
        var text = File.ReadAllText(Path.Combine(RepoRoot.Find(), "docs/constitution/constitution.md"));
        Assert.DoesNotMatch(new Regex(UnconditionalDotFallback, RegexOptions.IgnoreCase | RegexOptions.CultureInvariant),
            Regex.Replace(text, @"\s+", " "));
    }

    [Theory]
    [InlineData("docs/constitution/constitution.md")]
    [InlineData("docs/constitution/constitution-summary.md")]
    public void Constitution_LetsNoChangeOfProviderDelayAGraceReason(string relativePath)
        => Assert.DoesNotMatch(new Regex(ProviderChangeDelaysGraceReason, RegexOptions.IgnoreCase | RegexOptions.CultureInvariant),
            Regex.Replace(File.ReadAllText(Path.Combine(RepoRoot.Find(), relativePath)), @"\s+", " "));

    /// <summary>
    /// The shape matches the sentences the maintained documents held until that decision, and none of those that replaced them.
    /// </summary>
    [Theory]
    [InlineData("For a Grace marker the same two conditions settle that the name is an opened property, even with a single provider.", true)]
    [InlineData("So does a Grace marker on an opened name if a module `open` can intervene up to and including the provider's level.", true)]
    [InlineData("On an opened name the marker waits if a module may change the provider or make an enclosing algorithm infer the name.", true)]
    [InlineData("One provider settles why a Grace marker on the name is refused under the same conditions.", true)]
    [InlineData("A module's `open` at the provider's level or nearer keeps the marker waiting.", true)]
    [InlineData("It also waits if a module's `open` can stand at that level or nearer, because the provider can then change.", true)]
    [InlineData("Report it before selection under the same two conditions, one provider being enough, because its message says why.", true)]
    [InlineData("On an opened name the marker waits if a module may take away its last provider or make an enclosing algorithm infer the name.", false)]
    [InlineData("A Grace marker on an opened name waits if every `open` that supplies the name follows a reference a module can undo.", false)]
    [InlineData("A module's own `open` does neither by itself, wherever it stands.", false)]
    public void ProviderChangeDelaysGraceReason_MatchesTheSentencesItWasWrittenFor(string sentence, bool stale)
        => Assert.Equal(stale, Regex.IsMatch(sentence, ProviderChangeDelaysGraceReason, RegexOptions.IgnoreCase | RegexOptions.CultureInvariant));

    /// <summary>
    /// A RESOURCE LIMIT IS NO REASON TO WAIT (owner decision of 2027-01-01; MOD-10 and RUN-03). The two documents that state the law
    /// never again give a required check that runs out of resources as a reason for waiting, and MOD-10 and RUN-03 both say what
    /// happens instead. The rule documents and the sources are scanned with the other superseded rules below.
    /// </summary>
    [Theory]
    [InlineData("docs/constitution/constitution.md", "An unknown answer is no reason to wait", "It can never admit one by leaving a required check undone")]
    [InlineData("docs/constitution/constitution-summary.md", "A limit that the initial checks of a loading branch reach refuses the program", null)]
    public void Constitution_GivesNoResourceLimitAsAReasonToWait(string relativePath, string required, string? alsoRequired)
    {
        var text = Regex.Replace(File.ReadAllText(Path.Combine(RepoRoot.Find(), relativePath)), @"\s+", " ");
        Assert.DoesNotMatch(new Regex(ExhaustedAnalysisWaits, RegexOptions.IgnoreCase | RegexOptions.CultureInvariant), text);
        Assert.Contains(required, text, StringComparison.OrdinalIgnoreCase);
        if (alsoRequired is not null) Assert.Contains(alsoRequired, text, StringComparison.OrdinalIgnoreCase);
    }

    /// <summary>The shape matches the sentences the maintained documents held until that decision, and none of those that replaced them.</summary>
    [Theory]
    [InlineData("a provisional signature failure leaves references that may gain implicit arguments, or analysis would exceed a materialization's structural limits.", true)]
    [InlineData("a declaration whose references may gain implicit arguments after a provisional signature failure, an analysis that exceeds its ledger, host-built content", true)]
    [InlineData("A member whose references may gain implicit arguments waits, as does a check beyond the analysis ledger or through a clause declaration", true)]
    [InlineData("Checks that need unresolved forwardings, exceed that bound or depend on a body shared across multiple sites in a host tree wait for selection.", true)]
    [InlineData("after parsing, only verdicts fixed by the single condition in MOD-10 can make a never-selected branch fail the program.", true)]
    [InlineData("A check that reaches a resource limit waits for the selection of the clause.", true)]
    [InlineData("Exhausting a structural allowance stops the operation under **Required analysis** above.", false)]
    [InlineData("A check whose analysis ledger runs out does not wait: the operation that admits the text stops.", false)]
    [InlineData("An initial check that reaches a static-structure limit refuses the program.", false)]
    [InlineData("Once the written text gives a reason to wait, the verdict waits and nothing more has to be done to settle it early.", false)]
    public void ExhaustedAnalysisWaits_MatchesTheSentencesItWasWrittenFor(string sentence, bool stale)
        => Assert.Equal(stale, Regex.IsMatch(sentence, ExhaustedAnalysisWaits, RegexOptions.IgnoreCase | RegexOptions.CultureInvariant));

    [Theory]
    [MemberData(nameof(StaleShapes))]
    public void CurrentRuleText_NeverUsesTheShapeOfASupersededRule(string pattern, string supersededRule)
    {
        var regex = new Regex(pattern, RegexOptions.IgnoreCase | RegexOptions.CultureInvariant);
        var hits = new List<string>();
        var scanned = 0;
        foreach (var (relativePath, text) in CurrentRuleTexts())
        {
            scanned++;
            var lines = text.ReplaceLineEndings("\n").Split('\n');
            for (var index = 0; index < lines.Length; index++)
            {
                if (regex.Match(lines[index]) is { Success: true } match)
                    hits.Add($"{relativePath}:{index + 1}: '{match.Value}'");
            }
        }

        // The source and Lean scan is not allowed to silently shrink to nothing.
        Assert.True(scanned > CurrentRuleDocuments.Length + 100, $"Only {scanned} files were scanned.");
        Assert.True(
            hits.Count == 0,
            $"Current-rule text uses the shape of a superseded rule ({supersededRule}):\n" + string.Join("\n", hits));
    }

    /// <summary>
    /// Every restatement of the operator-precedence ladder lists the tiers in the frozen
    /// order and names every tier. Tokens are compared by TIER, so a tier's internal spelling
    /// order and the presentation (a one-line ladder, a numbered list, the tutorial's
    /// reference table read bottom-up) are free.
    /// </summary>
    [Theory]
    [InlineData("AGENTS.md")]
    [InlineData("docs/design/language-rules/syntax.md")]
    [InlineData(".github/agents/katlang-generator.agent.md")]
    [InlineData("docs/prompts/katlang-generator.txt")]
    [InlineData("tutorial.md")]
    public void PrecedenceLadder_ListsTheFrozenTiersInOrder(string relativePath)
    {
        var text = File.ReadAllText(Path.Combine(RepoRoot.Find(), relativePath)).ReplaceLineEndings("\n");
        var tokens = relativePath switch
        {
            "docs/prompts/katlang-generator.txt" => NumberedLadderTokens(text),
            "tutorial.md" => ReferenceTableLadderTokens(text),
            _ => InlineLadderTokens(text),
        };

        var tier = 0;
        var tiersSeen = new HashSet<int>();
        foreach (var token in tokens)
        {
            // The smallest tier at or above the current one that spells the token: `-` is
            // additive right after `+` and prefix minus after the multiplicative tier.
            var next = -1;
            for (var candidate = tier; candidate < PrecedenceTiers.Length && next < 0; candidate++)
            {
                if (PrecedenceTiers[candidate].Contains(token))
                    next = candidate;
            }

            Assert.True(next >= 0, $"{relativePath}: `{token}` appears out of precedence order in the ladder [{string.Join(" ", tokens)}].");
            tier = next;
            tiersSeen.Add(tier);
        }

        Assert.True(
            tiersSeen.Count == PrecedenceTiers.Length,
            $"{relativePath}: the ladder [{string.Join(" ", tokens)}] does not name every precedence tier.");
    }

    /// <summary>
    /// The user-facing guides state the index base explicitly: selection counts from zero.
    /// </summary>
    [Theory]
    [InlineData("tutorial.md")]
    [InlineData(".github/agents/katlang-generator.agent.md")]
    [InlineData("docs/prompts/katlang-generator.txt")]
    public void UserFacingGuide_StatesZeroBasedIndexing(string relativePath)
    {
        var text = File.ReadAllText(Path.Combine(RepoRoot.Find(), relativePath));
        Assert.Contains("zero-based", text, StringComparison.OrdinalIgnoreCase);
    }

    [Theory]
    [InlineData("docs/design/language-rules/ownership-and-lookup.md")]
    [InlineData("tutorial.md")]
    [InlineData(".github/agents/katlang-generator.agent.md")]
    [InlineData("docs/prompts/katlang-generator.txt")]
    public void GraceGroupTranslation_StatesItsZeroWeightCondition_AndTheSplitCounterexample(string relativePath)
    {
        var text = File.ReadAllText(Path.Combine(RepoRoot.Find(), relativePath));
        Assert.Contains("Equal accumulated weights preserve their original relative order.", text);
        Assert.Contains("A contiguous equal-weight run moves as a unit when every parameter outside that run has zero weight.", text);
        Assert.Contains("Other moving parameters can split the run while preserving its relative order.", text);
        // The claims above are observed by GraceMovementLawTests and TutorialSemanticContractTests;
        // each maintained restatement must also show the witness that prevents a contiguity reading.
        Assert.Contains("K = a~ * 1000 + b~ * 100 + ~c * 10 + ~d", text);
        Assert.Contains("(c, a, d, b)", text);
        Assert.Contains("2413", text);
    }

    /// <summary>The canonical newline rule, verbatim (owner decision, issue #183, 2026-10-14).</summary>
    private const string CanonicalNewlineRule =
        "Newlines separate complete expressions by default. An incomplete expression continues when valid syntax "
        + "permits it, without consuming a new declaration. Otherwise, an independent expression or declaration begins "
        + "a new construct. Syntax that cannot stand alone but can legally continue the preceding expression attaches "
        + "backward. All decisions are syntactic, never based on evaluated values.";

    /// <summary>
    /// Issue #183 (owner decision 2026-10-14, refining Q-65): each normative statement of the
    /// line-final star law states the canonical newline rule verbatim, both attachment roles —
    /// an attached line-final star completes a spread, a detached one is multiplication — EOF,
    /// the protected declaration, and the exact-adjacency attachment test. The behavior is pinned
    /// by <c>LineFinalStarAttachmentTests</c>, <c>LineFinalStarLawTests</c> and the spec corpus;
    /// this guards the restatements.
    /// </summary>
    [Theory]
    [InlineData("AGENTS.md")]
    [InlineData("docs/design/language-rules/syntax.md")]
    public void LineFinalStarClassification_StatesTheCanonicalRuleAndBothAttachmentRoles(string relativePath)
    {
        var text = File.ReadAllText(Path.Combine(RepoRoot.Find(), relativePath)).ReplaceLineEndings("\n");
        Assert.Contains(CanonicalNewlineRule, text, StringComparison.Ordinal);
        Assert.Matches(@"(?i)\battached line-final star\b", text);
        Assert.Matches(@"(?i)\bdetached\b[^.]{0,80}\bmultiplication\b", text);
        Assert.Contains("#183", text, StringComparison.Ordinal);
        Assert.Contains("EOF", text, StringComparison.Ordinal);
        Assert.Contains("declaration", text, StringComparison.OrdinalIgnoreCase);
        Assert.Contains("IsDirectlyAttached", text, StringComparison.Ordinal);
    }

    /// <summary>
    /// The tutorial teaches the same law in user terms: the line-layout section states the canonical
    /// newline rule; the section on the star shows the attached spread row and the detached
    /// multiplication side by side, the declaration and EOF behavior, ordinary precedence, a
    /// spread-ending definition in both spellings; and the list of common mistakes names both
    /// readings and the same-line comma.
    /// </summary>
    [Fact]
    public void Tutorial_TeachesTheLineFinalStarAttachment_AndTheCanonicalNewlineRule()
    {
        var text = File.ReadAllText(Path.Combine(RepoRoot.Find(), "tutorial.md")).ReplaceLineEndings("\n");
        Assert.Contains(CanonicalNewlineRule, MarkdownSection(text, "### Line Layout"), StringComparison.Ordinal);

        var section = MarkdownSection(text, "### Spread or Multiplication?");
        Assert.Contains("Attached to the expression before it, `A*` is a spread", section);
        Assert.Contains("Separated by a space, `A *` is a multiplication", section);
        Assert.Contains("A = 1, 2, 3\nB = 2\n\nA*\nB *\n3\n```\n\n**Results:**\n```\n1\n2\n3\n6\n```", section);
        Assert.Contains("`A*` alone spreads `A`", section);
        Assert.Contains("following definition stays a definition", section);
        Assert.Contains("usual operator precedence", section);
        Assert.Contains("A = (1, 2)\nX = (A*)\n\nX\n```\n\n**Result:** `(1, 2)`", section);
        Assert.Contains("`X = A * X`", section);
        Assert.Contains("missing operand", section);

        var mistake = Assert.Single(
            MarkdownSection(text, "### Common Mistakes").Split('\n'),
            line => line.Contains("line-final `*`", StringComparison.OrdinalIgnoreCase));
        Assert.Contains("attached `A*`", mistake);
        Assert.Contains("detached `A *`", mistake);
        Assert.Contains("missing operand", mistake);
        Assert.Contains("usual operator precedence", mistake);
        Assert.Contains("`A*, B`", mistake);
    }

    /// <summary>
    /// The generator guidance states both readings of a line-final star (issue #183) beside the
    /// closing idioms, and carries the generated spec examples of both.
    /// </summary>
    [Theory]
    [InlineData(".github/agents/katlang-generator.agent.md")]
    [InlineData("docs/prompts/katlang-generator.txt")]
    public void GeneratorGuidance_StatesBothLineFinalStarReadingsAndTheClosingIdioms(string relativePath)
    {
        var text = File.ReadAllText(Path.Combine(RepoRoot.Find(), relativePath));
        Assert.Contains("an attached line-final star is a spread that completes the expression", text, StringComparison.Ordinal);
        Assert.Contains("a detached line-final star announces multiplication", text, StringComparison.Ordinal);
        Assert.Matches(@"`A\*` newline `B` is two rows", text);
        Assert.Matches(@"`[Aa]\*,` newline `[Bb]`", text);
        Assert.Contains("y = (A*)", text);
        Assert.Contains("[line-final-star-in-definition-continues]", text);
        Assert.Contains("[line-final-star-attached-at-eof-is-spread]", text);
    }

    private static string MarkdownSection(string text, string heading)
    {
        var start = text.IndexOf("\n" + heading + "\n", StringComparison.Ordinal);
        Assert.True(start >= 0, $"Missing section '{heading}'.");
        start += 1;
        var end = text.IndexOf("\n### ", start + heading.Length, StringComparison.Ordinal);
        return end < 0 ? text[start..] : text[start..end];
    }

    /// <summary>Loosest first. Prefix <c>-</c> is its own tier, above the multiplicative one.</summary>
    private static readonly string[][] PrecedenceTiers =
    [
        ["or"],
        ["xor"],
        ["and"],
        ["not"],
        ["<", ">", "<=", ">=", "==", "!="],
        ["+", "-"],
        ["*", "/", "div", "mod"],
        ["-"],
        ["^"],
    ];

    private static readonly HashSet<string> LadderOperators =
        [.. PrecedenceTiers.SelectMany(static tier => tier)];

    private static readonly Regex BacktickedToken = new("`([^`]+)`", RegexOptions.CultureInvariant);

    /// <summary>A one-line ladder <c>`or` &lt; `xor` &lt; … &lt; `^`</c>: from its first rung through `^`.</summary>
    private static List<string> InlineLadderTokens(string text)
    {
        var start = text.IndexOf("`or` < `xor`", StringComparison.Ordinal);
        Assert.True(start >= 0, "No one-line precedence ladder starting with `or` < `xor` was found.");
        var end = text.IndexOf("`^`", start, StringComparison.Ordinal);
        Assert.True(end > start, "The one-line precedence ladder does not reach `^`.");
        return OperatorTokens(text[start..(end + "`^`".Length)]);
    }

    /// <summary>The numbered list under "Operator precedence, lowest to highest:".</summary>
    private static List<string> NumberedLadderTokens(string text)
    {
        var header = text.IndexOf("Operator precedence, lowest to highest:\n", StringComparison.Ordinal);
        Assert.True(header >= 0, "No numbered precedence ladder was found.");
        var rungs = text[header..]
            .Split('\n')
            .Skip(1)
            .TakeWhile(static line => Regex.IsMatch(line, @"^\d+\. "));
        return OperatorTokens(string.Join("\n", rungs));
    }

    /// <summary>The reference table's operator rows from the Highest row to the Lowest row, read bottom-up.</summary>
    private static List<string> ReferenceTableLadderTokens(string text)
    {
        var header = text.IndexOf("| Operator | Description | Precedence |", StringComparison.Ordinal);
        Assert.True(header >= 0, "No operator reference table was found.");
        var rows = new List<string>();
        foreach (var line in text[header..].Split('\n').Skip(2))
        {
            Assert.StartsWith("|", line);
            rows.Add(line.Split('|')[1]);
            if (line.TrimEnd().EndsWith("| Lowest |", StringComparison.Ordinal))
                break;
        }

        rows.Reverse();
        return OperatorTokens(string.Join("\n", rows));
    }

    private static List<string> OperatorTokens(string ladder)
        => BacktickedToken.Matches(ladder)
            .Select(static match => match.Groups[1].Value)
            .Where(LadderOperators.Contains)
            .ToList();

    private static IEnumerable<(string RelativePath, string Text)> CurrentRuleTexts()
    {
        var root = RepoRoot.Find();
        foreach (var relativePath in CurrentRuleDocuments)
            yield return (relativePath, File.ReadAllText(Path.Combine(root, relativePath)));

        // Source comments and Lean doc comments state the same laws. Build output and
        // package caches (bin, obj, .lake) are not source.
        foreach (var (directory, pattern) in new[] { ("dotnet/src/KatLang", "*.cs"), ("lean", "*.lean") })
        {
            foreach (var path in Directory.EnumerateFiles(Path.Combine(root, directory), pattern, SearchOption.AllDirectories))
            {
                var relativePath = Path.GetRelativePath(root, path).Replace('\\', '/');
                if (relativePath.Split('/').Any(static segment => segment is "bin" or "obj" || segment.StartsWith('.')))
                    continue;

                yield return (relativePath, File.ReadAllText(path));
            }
        }
    }
}
