namespace KatLang;

/// <summary>
/// Stable machine-readable identity of a front-end <see cref="Diagnostic"/> family:
/// which lexical, parse, elaboration, module-loading, or source-processing condition
/// the diagnostic reports. One code covers one semantic family, not one reporting
/// call site — several distinct messages may deliberately share a code when they
/// describe the same condition, and the human-readable <see cref="Diagnostic.Message"/>
/// remains the presentation channel only, never the classification API.
///
/// <para><b>Stability.</b> Names and numeric values are stable public contract:
/// existing members are never renumbered, renamed, or removed; new families are
/// appended with new values. Hosts may persist the numeric values.</para>
///
/// <para><b>Coverage.</b> Every diagnostic produced by KatLang itself carries a
/// deliberate non-default code. Only externally constructed diagnostics (the
/// positional <see cref="Diagnostic"/> constructor leaves the code unset) use
/// <see cref="Unspecified"/>.</para>
/// </summary>
public enum DiagnosticCode
{
    /// <summary>
    /// No structured identity. This is the default for externally constructed
    /// <see cref="Diagnostic"/> values and the explicit compatibility state for
    /// legacy host-created diagnostics; KatLang-produced diagnostics never use it.
    /// </summary>
    Unspecified = 0,

    // ── Lexical ─────────────────────────────────────────────────────────────

    /// <summary>A character that no KatLang token can begin with.</summary>
    UnexpectedCharacter = 1,

    /// <summary>A string literal is missing its closing quote before the end of the line.</summary>
    UnterminatedStringLiteral = 2,

    /// <summary>A number literal rounds to infinity in Decimal128.</summary>
    NumberLiteralTooLarge = 3,

    // ── General syntax ──────────────────────────────────────────────────────

    /// <summary>
    /// A token appears where the grammar requires something else: an expected
    /// closing delimiter or keyword is missing, or a token cannot start or
    /// continue the construct being parsed.
    /// </summary>
    UnexpectedToken = 4,

    /// <summary>
    /// Semicolon used as an expression separator, which KatLang does not support
    /// (use a comma between expressions on one line, a new line where the
    /// context separates slots, or parentheses for one sequence value).
    /// </summary>
    UnsupportedSemicolon = 5,

    /// <summary>
    /// The parser's cumulative weighted recursion budget was exceeded: the source
    /// nests parentheses, brackets, braces, calls, operators, or patterns too
    /// deeply to parse safely (for a loaded module this budget also carries the
    /// module loader's live stack debt).
    /// </summary>
    NestingTooDeep = 6,

    /// <summary>
    /// A single flat operator/postfix chain is too deep for the front end's
    /// recursive visitors to process safely (per-chain limit, distinct from the
    /// cumulative <see cref="NestingTooDeep"/> budget).
    /// </summary>
    ExpressionChainTooDeep = 7,

    // ── Declarations and structure ──────────────────────────────────────────

    /// <summary>The same property name is defined more than once in one algorithm.</summary>
    DuplicateProperty = 8,

    /// <summary>
    /// An algorithm-level declaration (property/clause definition, deconstruction
    /// binding, or <c>open</c>) written inside parentheses; only <c>{ ... }</c>
    /// blocks and the root create declaration scopes.
    /// </summary>
    DeclarationInParentheses = 9,

    /// <summary>
    /// An <c>open</c> declaration used illegally as a declaration: more than one
    /// per algorithm, placed after properties or output, marked <c>public</c>,
    /// or written in expression position.
    /// </summary>
    InvalidOpenDeclaration = 10,

    /// <summary>
    /// The comma-separated <c>open</c> target list is malformed: a missing
    /// same-line first target, a dangling comma, a semicolon separator, or two
    /// targets without a comma between them.
    /// </summary>
    InvalidOpenTargetList = 11,

    /// <summary>
    /// An individual <c>open</c> target is not an open form (for example a
    /// parenthesized capture, a call-like dot-call, a grace-marked target, or
    /// another non-algorithm expression). This is the front-end counterpart of
    /// <see cref="EvalError.BadOpenForm"/> and maps to the same host-facing family.
    /// </summary>
    BadOpenForm = 12,

    /// <summary>Two clauses of one conditional algorithm have match-equivalent patterns.</summary>
    DuplicateBranchPattern = 13,

    /// <summary>Conditional algorithm branches disagree on top-level pattern arity.</summary>
    BranchArityMismatch = 14,

    /// <summary>Conditional algorithm branches disagree on top-level output arity.</summary>
    BranchOutputArityMismatch = 15,

    /// <summary>Clauses of one conditional algorithm mix <c>public</c> and non-public modifiers.</summary>
    ClauseVisibilityMismatch = 16,

    /// <summary>
    /// The grace marker <c>~</c> used where it is not defined: on a property
    /// name, on a compound (non-name) occurrence, on a collecting binding, or
    /// inside clause-head patterns — or written detached from the name it
    /// decorates (<c>~ x</c>, <c>x ~</c>; the marker must be directly attached:
    /// <c>~x</c>, <c>x~</c>) — or written on a name occurrence that is not one of
    /// its owner's own inferred parameters, so there is no inferred parameter for
    /// the marker to weight: an explicit parameter or clause binder, a parameter
    /// of an enclosing algorithm, a visible property, a builtin, an opened name, a
    /// dot member that always resolves structurally, or any occurrence on a closed
    /// level (under an explicit parameter list, or on a clause branch's own rows).
    /// Grace is valid on a free bare-name occurrence that becomes one of the
    /// inferred parameters of the algorithm whose rows contain it — whether or not
    /// the weight then moves it.
    /// </summary>
    InvalidGraceMarker = 17,

    /// <summary>
    /// A malformed star marker in or around a binding position: a detached or
    /// repeated collect marker, a collect marker without a binding name, a
    /// postfix spread marker inside a binding pattern, or a prefix collect
    /// marker in expression position.
    /// </summary>
    InvalidCollectMarker = 18,

    /// <summary>
    /// A collecting binding placed where the language does not allow one:
    /// directly among a clause family's call arguments (a family has one fixed
    /// call arity; a list or sequence pattern inside an argument may collect),
    /// more than one per pattern level or deconstruction pattern, or combined
    /// with repeated parameter names.
    /// </summary>
    InvalidCollectingBinding = 19,

    /// <summary>
    /// A spread expression used as a scalar operand (a unary, binary or comparison
    /// operand) instead of a whole expression-list slot
    /// (a selector slot of a postfix selection is such a slot: <c>Data[Indexes*]</c>).
    /// </summary>
    MisplacedSpread = 20,

    /// <summary>
    /// A parse-time arity gate rejected a call. NO front-end path produces this
    /// today: its only producer was the parser gate that counted a call's arguments
    /// when its callee was spelled <c>if</c>, retired by SYN-05 because arity belongs
    /// to the callable lexical resolution SELECTS and the parser cannot know that
    /// (a builtin name is an ordinary prelude binding any nearer declaration may
    /// shadow). Runtime fixed-arity call mismatches surface as
    /// <see cref="EvalError.ArityMismatch"/> against the resolved signature. The
    /// code is retained as public API and stays reserved for a genuine future
    /// front-end arity check — one decided by a resolved declaration, never by a
    /// callee's spelling. Pinned unproduced by
    /// <c>DiagnosticCodeTests.NoFrontEndPath_ProducesTheParseTimeArityCode</c>.
    /// </summary>
    ArityMismatch = 21,

    /// <summary>
    /// An algorithm has parameters but defines no output: a written parameter list (reported by the
    /// parser), or parameters inferred from what its definition uses (reported once inference has
    /// completed the signature).
    /// </summary>
    ExplicitParametersRequireOutput = 22,

    /// <summary>
    /// A name required inside a conditional branch or explicitly parameterized
    /// algorithm is not declared by the applicable closed parameter list or
    /// pattern. This includes both a directly written unresolved identifier and
    /// an implicit parameter required to produce a visible callable's value.
    /// </summary>
    UndeclaredIdentifier = 23,

    // ── Structural preflight ────────────────────────────────────────────────

    /// <summary>
    /// The program tree's weighted structural depth exceeds the safe processing
    /// limit (the front-end counterpart of <see cref="EvalError.AstDepthLimitExceeded"/>).
    /// </summary>
    AstDepthLimitExceeded = 24,

    /// <summary>
    /// The program tree contains a reference cycle, so it is not a valid KatLang
    /// program structure (the front-end counterpart of <see cref="EvalError.AstCycleDetected"/>).
    /// </summary>
    AstCycleDetected = 25,

    // ── Source-processing limits ────────────────────────────────────────────

    /// <summary>One source text (program or loaded module) exceeds the per-source length limit.</summary>
    SourceLengthExceeded = 26,

    /// <summary>
    /// The aggregate source limit is exceeded: the program's source, every module text accepted for
    /// parsing, and, for every further splice of an already loaded module, the source of the
    /// distinct modules that module's view resolved.
    /// </summary>
    AggregateSourceLengthExceeded = 27,

    /// <summary>A module import chain exceeds the nested module-import depth limit.</summary>
    ModuleImportDepthExceeded = 28,

    /// <summary>
    /// Another module download would exceed the module-count limit (every downloader
    /// invocation counts, whatever it returns; a load served from the run's module cache does not).
    /// </summary>
    ModuleCountExceeded = 29,

    /// <summary>
    /// Module content at this load position would nest deeper than the
    /// cumulative structural budget across the module chain allows.
    /// </summary>
    ModuleNestingTooDeep = 30,

    /// <summary>
    /// Source processing stopped because the host thread's remaining stack cannot
    /// safely elaborate the code, although it is within the structural depth limit:
    /// the module loader's walk, or the elaboration passes, ran out of stack. A
    /// conditional branch whose modules load on demand compiles when it is selected,
    /// on whatever stack evaluation has already used, so recursion before that
    /// selection counts too; a thread smaller than the documented 1 MiB minimum can
    /// cause it with no modules at all. Where it fires is host-dependent.
    /// </summary>
    ModuleElaborationStackExhausted = 31,

    // ── Module loading ──────────────────────────────────────────────────────

    /// <summary>
    /// A <c>load</c> directive is malformed or misplaced: used in a runtime
    /// expression, not given exactly one argument, or given a non-literal URL.
    /// </summary>
    InvalidLoadDirective = 32,

    /// <summary>
    /// A <c>load</c> URL is rejected by URL validation policy: not a valid
    /// absolute URL, not HTTPS, carrying user information, a host that is not a
    /// valid DNS name or IP address, or a host not on the configured allowlist.
    /// </summary>
    InvalidLoadUrl = 33,

    /// <summary>A module load cycle was detected: a module (transitively) loads itself.</summary>
    LoadCycle = 34,

    /// <summary>Fetching a module's source failed or returned no source text.</summary>
    LoadFetchFailed = 35,

    /// <summary>
    /// Downloaded module content is not valid KatLang source (for example the
    /// URL returned an HTML page).
    /// </summary>
    InvalidLoadedSource = 36,

    /// <summary>
    /// The program uses <c>load</c>, but module elaboration is unavailable in
    /// the current parser/run configuration (no downloader/module loader).
    /// </summary>
    LoadElaborationUnavailable = 37,

    /// <summary>
    /// An internal front-end invariant was violated (for example module
    /// elaboration left an unresolved load directive in the AST). Indicates a
    /// KatLang defect, not a problem with the source program.
    /// </summary>
    InternalError = 38,

    /// <summary>A property matches a completed parameter in its own or an enclosing lexical algorithm.</summary>
    ParameterPropertyCollision = 39,

    /// <summary>
    /// A postfix spread marker written detached from the expression it spreads
    /// (<c>values *</c> followed on its line by something it cannot multiply —
    /// a comma, a closer, a dot — e.g. <c>F(values *)</c>). The marker must be
    /// directly attached (<c>values*</c>);
    /// such a detached star is neither a spread nor a multiplication. A detached
    /// star that ENDS its physical line is multiplication instead (issue #183),
    /// so with no operand it is a missing-operand error, not this code.
    /// </summary>
    InvalidSpreadMarker = 40,

    /// <summary>
    /// A second independent item — another expression-list slot, another
    /// parameter pattern, or a declaration — begins on the same physical line
    /// as preceding content without the required slot separator or
    /// declaration row boundary (SYN-07A: whitespace never
    /// creates a slot boundary; <c>1 2</c>, <c>F(1 2)</c>, <c>2(3)</c>,
    /// <c>A[0](1)</c>, <c>P = a b</c>, <c>x = 1 y = 2</c>, and the clause head
    /// <c>F(a b) = a + b</c>). Same-line slots need
    /// <c>,</c>, a continuation needs an operator, and a declaration begins a
    /// new line; inside a parameter-pattern list the comma is the only repair,
    /// and the report says so. Recovery keeps the item where it was written,
    /// as the next slot of the same list, the next pattern of the same
    /// parameter list, or as the declaration.
    /// </summary>
    UnseparatedSameLineItem = 41,

    /// <summary>
    /// An <c>open</c> target's first name is owned by a PARAMETER. <c>open</c> is
    /// resolved statically, and lexical ownership still applies to the target
    /// name: the nearest binding of the head name of <c>open Lib</c> or
    /// <c>open Lib.Sub</c> is a parameter of the opening algorithm or of an
    /// enclosing one (written, inferred, lifted, collecting, grouped, or a
    /// branch pattern binder), so that parameter owns the name — and a parameter
    /// cannot be opened. The front end reports this instead of searching farther
    /// outward for a same-named property or algorithm (SYN-03 / F2). The program
    /// root's phantom signature is not a callable binding and never produces it.
    /// </summary>
    OpenTargetIsParameter = 42,

    /// <summary>
    /// A number literal the lexer scanned that is not a valid KatLang number.
    /// The number scan admits any Unicode decimal digit (category Nd, per UTF-16
    /// code unit) so that a digit never starts an identifier, but only the ASCII
    /// digits 0-9 form a value, so text such as U+0663 (ARABIC-INDIC DIGIT THREE)
    /// reaches Decimal128 parsing and is rejected there. A nonzero significand
    /// that rounds to zero also gets this code, with an underflow message. Distinct from
    /// <see cref="NumberLiteralTooLarge"/>, which is reserved for a well-formed
    /// literal that rounds to infinity in Decimal128. A placeholder
    /// zero token covering the literal keeps the parser going.
    /// </summary>
    InvalidNumberLiteral = 43,

    /// <summary>
    /// An <c>open</c> target resolves to an algorithm that is no provider: a clause family, or an
    /// algorithm whose effective parameter list is not empty. Every top-level parameter pattern is
    /// one input — written, inferred or lifted, a collecting one, and a structural pattern that
    /// binds no name (<c>F([])</c>, <c>F(())</c>). <c>open</c> imports the members of a namespace
    /// and never creates the activation that would bind those inputs (there is no
    /// <c>open Lib(5)</c>), so the target is refused rather than given an invented
    /// meaning. Decided after signature completion, when inferred parameters are final, and
    /// reported at the open target; the evaluator refuses the same target with
    /// <see cref="EvalError.IllegalInOpen"/>, the host-facing family this code maps to. A
    /// parameterized HEAD of a dotted target (<c>open Lib.Sub</c> with <c>Lib(p)</c>) is
    /// navigated by identity like any structural receiver; only the resolved provider counts.
    /// </summary>
    IllegalInOpen = 44,

    /// <summary>
    /// An <c>open</c> target does not resolve to an algorithm: its first name is not a
    /// property visible from the opening algorithm (an open target's head resolves through
    /// the enclosing declarations and the prelude, never through another <c>open</c>), or a
    /// dotted step names a member its receiver does not declare, declares privately (an
    /// <c>open</c> path selects public members only), or declares only inside a conditional
    /// branch (a clause family exposes no members). <c>open</c> is resolved statically, so the
    /// target is invalid whether or not any name is ever looked up through it; the evaluator
    /// refuses the same target (unknown name, unknown or non-public property, local-only
    /// branch member) as soon as a lookup consults the opening level's opens. Reported at the
    /// open target, after signature completion, beside the <see cref="IllegalInOpen"/>
    /// provider rule.
    /// </summary>
    UnresolvedOpenTarget = 45,

    /// <summary>
    /// The diagnostic list is INCOMPLETE: the operation reported more diagnostics than
    /// <see cref="SourceProcessingLimits.MaxDiagnosticCount"/> allows one list to keep. The list
    /// holds exactly the first diagnostics an unbounded list would hold, in order, and this one
    /// diagnostic (no position; the severity of the most severe diagnostic it stands for, so an
    /// error whenever an error was omitted and a warning when only warnings were) is always its
    /// last entry; later diagnostics were neither stored nor formatted. It is the host's structured
    /// signal that a list was truncated — never a fact about any one place in the source.
    /// </summary>
    DiagnosticCountExceeded = 46,

    // 47 is permanently unused (a removed family).

    /// <summary>
    /// A SEQUENCE pattern with exactly one non-collecting item — <c>F((x)) = …</c>,
    /// <c>F(((x, y))) = …</c>, <c>F(([x])) = …</c>, at any nesting level of a clause head.
    /// KatLang has no one-item sequence value (a one-item sequence IS its item), so such a
    /// pattern describes a boundary no value has and could never match; the one-element
    /// structural pattern is the list pattern <c>[x]</c>, and a plain name binds a whole value.
    /// The collector-only <c>(*xs)</c> is valid (a collector is variadic), and the head's own
    /// parentheses are the call's argument list, never a sequence pattern. Reported over the
    /// pattern's parentheses. Expression grouping is unaffected: <c>(x)</c> in an expression is
    /// <c>x</c>.
    /// </summary>
    SingletonSequencePattern = 48,

    /// <summary>
    /// BARE FORWARDING cannot supply a parameter of the forwarded callable (FWD-02). A definition
    /// with an explicit parameter list or a clause-branch pattern whose ONE row is a bare callable
    /// (<c>A(p) = F</c>) forwards <c>F</c> the EXISTING bindings of <c>F</c>'s parameter names — by
    /// name, never by position — and the list is closed: a required parameter that no existing
    /// binding has the name of (<c>F(q)</c> under <c>A(p) = F</c>) is never renamed from another
    /// parameter or added to the list, and a parameter whose pattern the definition does not declare
    /// (<c>Single([x])</c> under <c>G(x) = Single</c>) is never reshaped from a same-named binding.
    /// The explicit call (<c>A(p) = F(p)</c>, <c>G(x) = Single(x)</c>) passes arguments as written.
    /// Reported at the bare reference, once per parameter that cannot be supplied.
    /// </summary>
    UnforwardableParameter = 49,

    /// <summary>
    /// A clause family is used as a value in a formula (<c>F = G + 1</c>), but formula lifting cannot
    /// name its argument positions. Formula lifting forwards arguments by parameter NAME, and a
    /// family's lifting signature is one whole-value slot per top-level position, named by the plain
    /// parameter the clauses bind there — literal, structural and binderless patterns name nothing.
    /// A position no clause binds with a plain parameter, clauses that bind it under different names,
    /// or two positions taking one name leave the family without a formula-lifting signature, and no
    /// name is ever invented for it. The family stays explicitly callable
    /// (<c>F(n) = G(n) + 1</c>). Reported at the reference.
    /// </summary>
    UnliftableClauseFamily = 50,

    /// <summary>
    /// BARE FORWARDING names a callable that has no parameter names to forward by (FWD-02). A
    /// definition with an explicit parameter list or a clause-branch pattern whose ONE row is a bare
    /// callable (<c>W(x) = U</c>, or through an alias, <c>W(x) = UA</c> with <c>UA = U</c>) supplies
    /// that callable's parameters from existing bindings of the SAME NAMES, so it needs a callable
    /// whose parameters all have names. A clause family whose clauses do not name every argument
    /// position with one plain parameter (a position no clause binds that way, clauses that bind it
    /// under different names, or two positions taking one name) has none, so the definition is an
    /// error of the definition — never a silent zero-argument read of the callable. The callable
    /// itself stays valid and callable with explicit arguments (<c>W(x) = U(x, 0)</c>), and an alias
    /// of it (<c>UA = U</c>) is a valid alias. Reported once at the bare reference. Unlike
    /// <see cref="UnforwardableParameter"/>, no single parameter is at fault: the callable exposes no
    /// named parameters at all.
    /// </summary>
    UnforwardableCallable = 51,

    /// <summary>
    /// A WRITTEN name resolves through <c>open</c> to two or more DIFFERENT providers at the same
    /// open level, so it names no single declaration (Q-29 A-U, decided 2026-10-06). Opened
    /// providers may expose the same name — the overlap itself is valid — but a written occurrence
    /// that reaches such a level is invalid source wherever it is written and whether or not
    /// evaluation would ever demand it: in an unused property or argument, an unselected branch, an
    /// uninvoked callback, a closed or inferring body, and in callee position alike, as is a dot
    /// edge whose lexical fallback is certainly selected (<c>5.X</c>). Providers are counted by
    /// semantic identity (Q-19 D-I), so one provider reached through two spellings is no
    /// ambiguity, and lexical precedence decides first (an owned declaration or a nearer open level
    /// that provides the name once wins). Reported at the written occurrence (a dot fallback's
    /// member name). The evaluator's twin, for a lookup only evaluation decides (a dot fallback
    /// the receiver decides, a host-built tree), is <see cref="EvalError.AmbiguousOpen"/>; both are
    /// <see cref="KatLangErrorCode.AmbiguousOpen"/>.
    /// </summary>
    AmbiguousOpen = 52,

    // 53-57 were the double-quoted string and interpolation diagnostics (STR-02), removed with
    // those features (STR-03, November 2026). The values are retired, never reused.

    /// <summary>
    /// The RETIRED colon selection (October 2026): <c>:</c> is not KatLang syntax. Selection is
    /// written with postfix brackets on the receiver's line — <c>Pair[0]</c> for <c>Pair:0</c>,
    /// <c>Grid[0][1]</c> for <c>Grid:0:1</c>, <c>Data()[0]</c> for <c>Data():0</c>. Reported over
    /// the <c>:</c> and its old selector (a same-line <c>expr:selector</c>, recovered as the
    /// equivalent selection) or at a <c>:</c> with no receiver.
    /// </summary>
    RetiredColonSelection = 58,

    /// <summary>
    /// A misplaced <c>meta</c> modifier (CallReference S1, October 2026): <c>meta</c> may modify
    /// only a plain, fixed parameter name written once at the top level of an ordinary explicit
    /// parameter list — <c>Capture(meta operation) = operation</c>. Reported for <c>meta</c> before
    /// a collecting binding, a nested or structural pattern or a literal, for a META name repeated
    /// in its head, and for a META binder in a clause family (a head with a literal or several
    /// clauses). Lean: <c>ParameterPattern.metaViolation?</c>, <c>invalidMetaParameterMessage</c>.
    /// </summary>
    InvalidMetaParameter = 59,

    /// <summary>
    /// Inferred parameters cannot be decided. Detection: implicit input classification remains self-dependent at the
    /// structural least information fixed point. Selection: a recursive inference does not settle (its state repeats with a
    /// period above one), or the <c>.Algorithm</c> links have no unique grounded reading. A recursive group that settles is
    /// completed, not reported. Resource exhaustion is <see cref="StaticStructureLimitExceeded"/>, never this code.
    /// </summary>
    SelfDependentInferredParameters = 60,

    /// <summary>Static structure analysis exceeded its operation work or memory admission bound.</summary>
    StaticStructureLimitExceeded = 61,

    /// <summary>
    /// A written bare reference to <c>load</c> (X-36 / Q-62, October 2026): <c>X = load</c>,
    /// <c>load + 1</c>, <c>F(load)</c>. Only the call form <c>load('url')</c> is special — the static
    /// module directive (MOD-07); the bare name is an ordinary reference and the runtime prelude holds
    /// no loader value, so it is reported before evaluation, wherever it is written and whether or
    /// not evaluation would demand it. Source cannot give the name a binding
    /// (<see cref="ReservedLoadBinding"/>); a reference that a declaration of the name does bind —
    /// the one the parser reported and kept, or a host-built tree's — is never reported.
    /// </summary>
    UnboundLoadReference = 62,

    /// <summary>
    /// A double quote outside a comment or a single-quoted string (STR-03, November 2026).
    /// KatLang has ONE string literal form, raw single-quoted text (<c>'text'</c>): double-quoted
    /// strings and string interpolation are not KatLang syntax. Reported once per scanned run,
    /// over the whole run: from the double quote through the next double quote on the same
    /// physical line (both included), or to the end of that line when there is none — an unclosed
    /// run is this code alone, never also <see cref="UnterminatedStringLiteral"/>. Nothing inside
    /// the run is interpreted (no escape, no brace), and the run is recovered as one string
    /// literal that can never become a module URL. A double quote inside a single-quoted string
    /// (<c>'say "hi"'</c>) or a comment is ordinary text.
    /// </summary>
    UnsupportedDoubleQuotedString = 63,

    /// <summary>
    /// A declaration's output-spreading marker is separated from the name or the <c>)</c> it
    /// follows (<c>A * = x, y</c>, <c>F(x) * = x, x</c>). The marker is written directly
    /// attached: <c>A* = x, y</c>, <c>F(x)* = x, x</c>. Recovery keeps the marked declaration.
    /// </summary>
    DetachedOutputSpreadMarker = 64,

    /// <summary>
    /// A declaration head carries more than one output-spreading marker (<c>A** = x, y</c>).
    /// A declaration is marked with exactly one <c>*</c>; recovery keeps one marker.
    /// </summary>
    RepeatedOutputSpreadMarker = 65,

    /// <summary>
    /// The output-spreading marker is written on a declaration whose callable is declared
    /// elsewhere: a transparent alias (<c>B* = A</c>), a runtime-target alias (an enclosing
    /// parameter, an <c>.Algorithm</c> link, a parameter-rooted member path, or an alias of one)
    /// or a module holder (<c>M* = load('url')</c>). An alias inherits the marker of the
    /// declaration it denotes; to spread the output of calls to the alias itself, declare a marked
    /// wrapper (<c>B(x, y)* = A(x, y)</c>).
    /// </summary>
    OutputSpreadMarkerOnAlias = 66,

    /// <summary>
    /// Some clauses of a clause family carry the output-spreading marker and others do not.
    /// The marker belongs to the whole family: write it on every clause or on none.
    /// </summary>
    MixedOutputSpreadMarkers = 67,

    /// <summary>
    /// An assignment-deconstruction target carries the output-spreading marker
    /// (<c>a*, b = …</c>). Deconstruction targets are values, not callable declarations;
    /// the marker is not allowed there.
    /// </summary>
    OutputSpreadMarkerOnDeconstructionTarget = 68,

    /// <summary>
    /// A bare reference to a declaration written with the output-spreading marker stands in an
    /// argument slot (or as an extension-call receiver) where only parameter inference decides
    /// whether it becomes a call — the declaration has no required parameter of its own and its
    /// body could lift one (<c>P* = Q + 0</c> over a <c>Q</c> that takes or can itself lift an
    /// argument; a body that reaches no such declaration is certainly read, and is no error) — and
    /// that decision would also change how a later argument of the same builtin call is treated
    /// (<c>reduce(P, Add, Inc)</c>: after a spread, <c>Inc</c> is no longer the initial value).
    /// Write <c>P(…)</c> to call it (its result is spread), or <c>{ P }</c> to read it without
    /// arguments as one value.
    /// </summary>
    OutputSpreadReferenceNeedsCall = 69,

    /// <summary>
    /// A clause branch that loads its module on demand was selected, and elaborating it would hand a
    /// member of the module it loads an ENCLOSING parameter implicitly, by formula lifting or bare
    /// forwarding (a member <c>X</c> that needs <c>y</c> would receive the <c>y</c> of the algorithm
    /// the family is written in), although the family's clauses, as written, do not read that
    /// parameter. The declarations around the family were classified before the module was known,
    /// so the branch is refused when it is selected and its body never runs. A branch that loads
    /// its module on demand passes enclosing parameters to that module only explicitly: write
    /// <c>X(y)</c>. Reported by the selecting evaluation
    /// (<see cref="KatLangErrorCode.DeferredBranchForwardsEnclosingParameter"/>), never by the parse;
    /// a branch that is never selected never reports it.
    /// </summary>
    DeferredBranchForwardsEnclosingParameter = 70,

    /// <summary>
    /// A WARNING, never an error (Q-49): a clause of a clause family is written after an unconditional
    /// catch-all clause of the same family, so no call ever selects it. A family call selects the first
    /// matching clause in written order, and a catch-all — a plain binder in every top-level argument
    /// position, each name written once (<c>F(x)</c>, <c>F(x, y)</c>) — matches every argument without
    /// inspecting one. Reported once on each later clause of the same top-level arity, over its head from
    /// the family name through the closing parenthesis, and naming the catch-all by its head and line.
    /// A head with a repeated name (<c>F(x, x)</c>), a literal, a list pattern or a sequence pattern
    /// checks its arguments and is no catch-all. A later clause whose head is match-equivalent to an
    /// earlier one reports <see cref="DuplicateBranchPattern"/>, and one of another arity
    /// <see cref="BranchArityMismatch"/>. Neither gets this warning, and independent errors still apply:
    /// a duplicate of the wrong arity reports both errors. The diagnostic is advisory: every clause, its order and
    /// its body are kept, the program runs, and reordering stays the author's decision, because moving
    /// a clause before the catch-all changes which arguments a call inspects. Reported for written
    /// source only; a host-built tree gets no such diagnostic.
    /// </summary>
    UnreachableClauseAfterCatchAll = 71,

    /// <summary>
    /// A source declaration introduces a binding named exactly <c>load</c> (Q-62, decided November
    /// 2026). The name is reserved for the module directive <c>load('url')</c>, which is recognized
    /// by its spelling whatever a nearer scope declares, so a declaration of the name could never be
    /// called as written. Every written binding position is covered: a property or alias
    /// (<c>load = 5</c>), an algorithm or clause name (<c>load(x) = x + 1</c>), a public or nested
    /// member, a parameter (<c>Apply(load) = …</c>) at any pattern depth (<c>Read([load])</c>), a
    /// collecting parameter (<c>Read(*load)</c>), a <c>meta</c> parameter and an
    /// assignment-deconstruction target (<c>first, *load = …</c>). Reported at the declared name,
    /// whether or not anything reads it; the comparison is the ordinary case-sensitive one, so
    /// <c>Load</c> is an ordinary name. Recovery keeps the declaration. In a downloaded module it is
    /// reported once at the load site and the module is refused. Reported for written source only:
    /// a host-built tree is not judged.
    /// </summary>
    ReservedLoadBinding = 72,

    /// <summary>
    /// A written read that can never pass its owner's access check where the evaluator makes that check (owner
    /// decision of 2026-12-09, Option B; Lean <c>neverPassingReads</c>): the member a written dot path selects from
    /// a statically known declaration — reached directly (<c>G.F</c>) or through transparent references to
    /// declarations (<c>R = G</c>, then <c>R.F</c>) —, the member an <c>open</c> provides for a written name, or a
    /// member an <c>open</c> target's walk selects, is local-only on a parameter or clause binder of an owner that
    /// is not lexically around the site of that check, so no call of the owner can ever be active there. Reported
    /// before anything is evaluated, wherever the read is written — a row, a property body, an unused branch or
    /// property, a transparent reference's own row, a callee or argument, a loop step, an <c>.Algorithm</c> member
    /// step — at the written path's span (an <c>open</c> target's, or the name's), naming the member, the
    /// parameter and the owner, as <see cref="KatLangErrorCode.LocalOnlyProperty"/>, the code the evaluator's
    /// refusal of the same access carries. A receiver known only at run time (a parameter, a call result, a value
    /// <c>.Algorithm</c> or a builtin produces) and a host-built tree stay with the evaluator's refusal. A
    /// transparent reference's own row is judged where it is
    /// written, whatever reads the reference (owner decision of 2026-12-10), and an <c>open</c> walk through the
    /// reference where the <c>open</c> is written; neither judgment rescues the other.
    /// </summary>
    LocalOnlyProperty = 73,

    /// <summary>
    /// A WARNING, never an error (VAR-06, issue #157; owner decision of 2026-12-16, Option C): the written right-hand
    /// side of an assignment deconstruction surely supplies a number of items its targets cannot take, as in
    /// <c>x, y = 1</c>. Fixed targets take exactly as many items as there are targets, and a pattern with a collecting
    /// target (<c>x, *rest = …</c>) at least as many as its fixed targets. Reported once per written assignment, read
    /// or not, over the target list from the first marker or name through the last name, with the required and the
    /// supplied count. The supplied count is the one the assignment itself opens the captured right-hand side to, and
    /// it is known only for literals, <c>()</c>, rows, groups, lists and declaration-free blocks made of them, and
    /// spreads of those. Every item of a list must also be certain to finish: in <c>x, y = [1 / 0]</c> the list's
    /// construction fails before the count check, so there is no warning. Everything else, such as a call, a name or a
    /// member path, is unknown and gets no warning. An assignment the parser had to
    /// recover gets its errors alone. The diagnostic is advisory: the program runs as before, and reading a target
    /// still raises the evaluation's <see cref="KatLangErrorCode.ArityMismatch"/>. Reported for written source only.
    /// </summary>
    DeconstructionCountMismatch = 74,
}
