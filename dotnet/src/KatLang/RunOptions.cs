namespace KatLang;

/// <summary>
/// Per-run configuration for <see cref="KatLangEngine"/> and <see cref="Parser"/>: resource
/// limits, cancellation, host operations, module loading, a random seed, the host
/// decimal-places settings, and passive root-property observation — every option a run has, in
/// one place.
/// <para><b>Defaults.</b> <c>new RunOptions()</c> — and a <c>null</c> options argument, which
/// means the same — runs with <see cref="KatLang.EvaluationLimits.Default"/> and
/// <see cref="KatLang.SourceProcessingLimits.Default"/>, no cancellation, no host operations,
/// no module loading (a program using <c>load</c> gets a diagnostic and nothing is fetched),
/// fresh entropy for random operations, no host decimal-places setting (canonical
/// full-precision display unless the program root declares its own <c>MinDecimalPlaces</c> or
/// <c>MaxDecimalPlaces</c>), and no property observation.</para>
/// <para><b>Lifetime.</b> Every member is init-only; collection inputs are snapshotted when the
/// object is initialized. Configuration is safe to share across sequential and
/// concurrent runs: each run creates its own budgets, caches, and random stream, and no run
/// changes the options. Allowed-host entries, and the pair of <see cref="AllowedHosts"/> and
/// <see cref="AllowAnyHost"/>, are validated at parse/run entry; each decimal-places
/// setting and every limit setting is validated during initialization, and the decimal-places
/// PAIR (a minimum never above the maximum) where a run begins. Delegate closures and cancellation
/// sources remain host-owned mutable state, so shared delegates must support concurrent calls.
/// A host that
/// cancels runs individually creates one options object per run and shares the heavier parts
/// (one <see cref="KatLang.EvaluationLimits"/>, one <see cref="KatLang.HostOperations"/>
/// set) between them.</para>
/// </summary>
public sealed class RunOptions
{
    /// <summary>Operation-scoped test observer for front-end work and the diagnostic queries it captures.</summary>
    internal FrontEndTraversalObservations? TraversalObservations { get; init; }

    /// <summary>
    /// The largest valid count of displayed decimal places: the upper bound of the inclusive range
    /// <c>0</c> through <c>99</c> shared by every decimal-places setting — a program root's own
    /// <c>MinDecimalPlaces</c> and <c>MaxDecimalPlaces</c> properties, <see cref="MinDecimalPlaces"/>
    /// and <see cref="MaxDecimalPlaces"/> here, and <see cref="RunResult.WithHostDecimalPlaces"/>.
    /// It is a VALIDITY bound, not a clamping ceiling like the <c>MaxSupported*</c> limits: a count
    /// outside the range is rejected, never clamped — a program's property with a diagnostic, a
    /// host setting with <see cref="ArgumentOutOfRangeException"/>. It counts decimal PLACES, which
    /// are not significant digits. Like the public <c>MaxSupported*</c> constants, this is a
    /// versioned contract bound, not a runtime capability query. Consumers compile the constant
    /// into their assemblies; if a future release changes the bound, recompile consumers to use
    /// the new value.
    /// </summary>
    public const int DecimalPlacesLimit = 99;

    private readonly int? _minDecimalPlaces;
    private readonly int? _maxDecimalPlaces;
    private readonly IReadOnlyList<string>? _allowedHosts;

    /// <summary>
    /// Injected asynchronous code fetcher — the ONE source-loading contract: URL and the
    /// active source-processing cancellation token to source text. Eager downloads receive
    /// <see cref="SourceProcessingCancellationToken"/> unchanged; deferred branch downloads
    /// receive a token linked to it and to the shared materialization's active consumers. A host with the
    /// source already in memory returns <c>ValueTask.FromResult(text)</c> and source processing
    /// completes synchronously; a networked host awaits ordinary managed I/O (for example
    /// <c>HttpClient.GetStringAsync(url, token)</c>) and source processing genuinely suspends
    /// until the download completes.
    /// <para>Configuring a downloader selects the ASYNCHRONOUS entry points
    /// (<see cref="KatLangEngine.RunAsync"/>, the async conveniences, and
    /// <see cref="Parser.ParseAsync"/>): the synchronous entry points cannot suspend for a
    /// download and reject a downloader-configured options object with
    /// <see cref="InvalidOperationException"/> before parsing anything. If this property is null,
    /// the configuration does not provide module elaboration support, so any source that uses
    /// <c>load</c> is rejected by the public parser/run pipeline with a diagnostic.</para>
    /// <para>Neither analysis nor execution calls the delegate if the root's initial lexer or
    /// parser reports an error. Warnings alone allow requests. Cancellation triggered only
    /// inside a skipped download cannot occur.</para>
    /// <para>KatLang performs no ambient downloading: the library owns no HTTP transport and
    /// ships no default downloader, so every byte of module source arrives through this
    /// delegate. <see cref="AllowedHosts"/> (or <see cref="AllowAnyHost"/>, which lifts the
    /// list) governs which source-written load targets KatLang hands to the delegate; transport
    /// behavior after that — connections, timeouts, and any redirect policy — is owned entirely
    /// by the host implementation.</para>
    /// <para><b>What the delegate receives.</b> Only a target KatLang admitted (an absolute
    /// <c>https</c> URL without user information whose host is allowed — see
    /// <see cref="AllowedHosts"/> and <see cref="AllowAnyHost"/>), in ONE canonical form: <c>https://</c>, the host in its
    /// lower-case ASCII (IDNA) form or as a canonical IP literal, the port when it is not 443,
    /// and the escaped path and query as <see cref="Uri"/> normalizes them — never a fragment.
    /// That URL is also the module's identity: equivalent spellings in the program share one
    /// download, load cycles are detected on it, and diagnostics name it — its query string
    /// included, so a module URL must not carry a secret. Every load a module
    /// makes — nested modules, and modules a conditional branch loads only when evaluation
    /// selects it — reaches the delegate through the same checks, with the same token rules.</para>
    /// <para><b>What the delegate must enforce itself.</b> KatLang never sees what the URL
    /// resolves to: the delegate must refuse (or re-validate) redirects, apply any DNS or
    /// IP-address policy (a DNS name can resolve to a private or loopback address), and bound
    /// time and response size. Each invocation counts against
    /// <see cref="KatLang.SourceProcessingLimits.MaxModuleCount"/> whatever it returns, including
    /// cancellation after invocation (re-evaluations of a parsed tree share its loading budget); a
    /// thrown exception or faulted task becomes a <c>load: failed to fetch</c> diagnostic
    /// quoting a bounded, escaped excerpt of its message — or naming the exception's type when
    /// reading its <see cref="Exception.Message"/> throws — unless cancellation decides it (see
    /// <see cref="SourceProcessingCancellationToken"/>), and a <c>null</c> result is a failed
    /// fetch as well. The delegate may be invoked from any thread and, for runs sharing this
    /// options object, concurrently.</para>
    /// <para><b>Capabilities.</b> Downloaded source is part of the program: it is elaborated
    /// and evaluated with every <see cref="HostOperations"/> member the run registers. However
    /// it is held, a module resolves free names in its own declarations, then the prelude, then
    /// its own opens, never at the load site; a name it cannot resolve is a parameter of the
    /// member that uses it. Admit only hosts whose code you would run yourself.</para>
    /// <para><b>Reentrancy (host contract).</b> The modules of a conditional branch load on
    /// demand, when evaluation first selects the branch, and a parsed program runs one such load
    /// at a time. A load is in progress from when it takes the loader's turn until it gives that
    /// turn back. That covers every call it makes to this delegate and the parsing and elaboration
    /// of what they return, not only the time a call is running. Loads made while the program is
    /// parsed are unaffected, because no evaluation of the program can exist yet.</para>
    /// <para>While a load is in progress, an evaluation that runs in the execution context of
    /// that load's downloader, and that selects a branch of the same parsed program whose modules
    /// are not loaded yet, is refused at once. The downloader's execution context is the delegate
    /// itself, its <c>await</c> continuations, and anything it starts while execution context
    /// flows (<c>Task.Run</c>, timers, threads). The rule also applies through nested loads of
    /// other programs that this context started. The refusal is an evaluation error with exactly
    /// one <see cref="DiagnosticCode.LoadCycle"/> diagnostic (<see cref="KatLangErrorCode.LoadCycle"/>),
    /// positioned at the branch's first <c>load</c> or its import site. It needs no cancellation
    /// token and is never an <see cref="OperationCanceledException"/>. KatLang cannot observe
    /// whether the downloader waits for that evaluation, so it refuses every such selection. A
    /// refusal prevents a possible cycle; it does not prove one, and an evaluation the downloader
    /// never waits for is refused too.</para>
    /// <para>A branch that is already loaded is always served. Otherwise a cancelled
    /// <see cref="SourceProcessingCancellationToken"/> takes precedence, then a cancelled
    /// evaluation token, then the refusal. A refused selection counts nothing against the load
    /// in progress, which completes normally, and the same selection succeeds once that load has
    /// finished. These are never refused: code that loads nothing, a branch that is already
    /// loaded, another parsed program, an evaluation started from any other execution context
    /// (it waits for the load as before), and an execution context captured during a load and
    /// used after that load finished.</para>
    /// <para>Work a downloader starts that does not depend on the download must not carry the
    /// downloader's execution context. From inside the delegate, suppress flow around the
    /// scheduling call only:
    /// <c>using (ExecutionContext.SuppressFlow()) task = Task.Run(...);</c>, with the suppression
    /// undone on the same thread before any <c>await</c>. That work then waits for the load like
    /// any other concurrent evaluation. Suppressing flow also drops the caller's other ambient
    /// state, such as culture and tracing context, for that work. Work that keeps the
    /// downloader's execution context is accepted only once the load has finished, and the
    /// delegate cannot observe that: the load goes on after the delegate returns, through
    /// parsing, elaboration and any further module it downloads.</para>
    /// <para>A downloader must never wait (<c>await</c>, <c>Wait</c>, <c>Result</c>) for an
    /// evaluation of the program it is loading for. Moving that evaluation out of the
    /// downloader's execution context removes the refusal and leaves the deadlock. KatLang
    /// also does not catch a downloader waiting for an evaluation that another context started,
    /// or a cycle through another program's load that this context did not start (described
    /// next); it makes no claim of deadlock freedom.
    /// <see cref="KatLangEngine.RunAsync(string, RunOptions?)"/> parses and evaluates its own
    /// private tree on every call, so only a host that evaluates a retained parsed tree through
    /// the <see cref="Evaluator"/> asynchronous entry points can meet this rule.</para>
    /// <para><b>Cycles through another program.</b> Across parsed programs the refusal covers
    /// exactly the loads this execution context started. When this program's downloader
    /// evaluates a second retained program, that evaluation starts the second program's load,
    /// and that load's downloader evaluates this program again, the last selection is refused
    /// as described above, through any number of programs. A load that another execution
    /// context started is different: an evaluation that selects its branch, or another
    /// not-yet-loaded branch of that program, is an ordinary consumer and waits for it. A host
    /// can therefore deadlock when it retains two or more parsed programs whose downloaders
    /// each wait for an evaluation of the other, and independent execution contexts (two
    /// concurrent requests, say) start their loads: each downloader's evaluation then waits for
    /// the load the other context started. Started from one context alone, the same downloaders
    /// get the refusal instead. In the deadlock no selection is refused and nothing times out:
    /// the evaluations never complete, and blocking downloaders keep their threads. Cancelling
    /// an evaluation that started one of the loads need not end it. That evaluation leaves (it
    /// returns once no downloader blocks its thread), but a load that the other program's
    /// waiting evaluation has joined keeps that evaluation as a consumer and is not abandoned;
    /// the token this delegate received then stays uncancelled, and an evaluation that was
    /// given only that token keeps waiting. The deadlock ends when a waiting evaluation is
    /// cancelled through an evaluation token of its own, or when a delegate stops waiting. It
    /// then unwinds as an ordinary cancellation of that one evaluation: each load completes or
    /// is abandoned like any other, and every branch stays loadable.</para>
    /// <para>To avoid it, never let a downloader wait for an evaluation of another retained
    /// program whose own downloads can lead back to an evaluation of the program being loaded.
    /// A host that cannot rule that out must give every evaluation a downloader waits for a
    /// deadline of its own (a token linked to the delegate's token and cancelled after a
    /// timeout), and stop waiting when it fires.</para>
    /// </summary>
    public Func<string, CancellationToken, ValueTask<string>>? DownloadCode { get; init; }

    /// <summary>
    /// Host cancellation for parsing, module fetching, and front-end source processing.
    /// The token is passed unchanged to <see cref="DownloadCode"/> for eager loads and linked
    /// with consumer cancellation for deferred branch loads, including their loader-gate wait. Cancellation
    /// is checked at front-end phase boundaries, immediately before and after each module
    /// fetch, and inside the elaboration passes in bounded blocks of work (per algorithm, per
    /// property or output row, and per settlement or expansion frame), so a cancelled pass stops
    /// within one such block. It does not cancel arbitrary evaluator computation after source processing has
    /// completed, but remains authoritative for later deferred module materialization;
    /// use <see cref="EvaluationCancellationToken"/> to cancel evaluation and
    /// <see cref="EvaluationLimits"/> to bound evaluator work.
    /// <para>When source processing observes cancellation, the escaping
    /// <see cref="OperationCanceledException"/> carries this exact token —
    /// including when the downloader's awaitable faults with a different exception or cancellation
    /// token while the host token is cancelled, and when the token is cancelled while the failure's
    /// message is read for the diagnostic (that read runs host code). A downloader cancellation or
    /// timeout without source or materialization cancellation remains an ordinary
    /// <c>load: failed to fetch</c> diagnostic.</para>
    /// <para>A tree returned by <see cref="Parser.ParseAsync"/> retains this token. Once it is
    /// cancelled, selecting any branch that still needs materialization throws
    /// <see cref="OperationCanceledException"/> carrying this token before starting the work,
    /// even with a fresh evaluation token or cached module source. Already materialized branches
    /// remain available. To keep deferred loading available across requests, choose a token that
    /// covers the tree's intended lifetime or use <see cref="CancellationToken.None"/>. After
    /// cancellation, parse again with a live token to compile further branches. The same rule
    /// applies during the evaluation phase of <see cref="KatLangEngine.RunAsync"/>.</para>
    /// </summary>
    public CancellationToken SourceProcessingCancellationToken { get; init; }

    /// <summary>
    /// Host cancellation for evaluation. Observed once at evaluation entry — an
    /// already-cancelled token prevents evaluation from starting — and then
    /// cooperatively at the evaluator's budget chokepoints: dynamic invocations, loop
    /// iterations (generic and optimized), argument evaluation, expression-work
    /// checkpoints, and collection/string reservations. Observation does not depend on
    /// any opt-in budget being configured, so cancellation also works under default
    /// <see cref="EvaluationLimits"/>. A final observation before completion prevents
    /// cancellation requested by the last evaluator operation from being missed; host
    /// flattening entry points also observe after their bounded atom projection. Failure
    /// projection observes the token at each inferred-parameter note and after rendering.
    /// <para>Separate from <see cref="SourceProcessingCancellationToken"/>, which
    /// governs parsing and module loading only. A host that wants one stop signal for
    /// the whole pipeline passes the same token to both properties.</para>
    /// <para>A cancelled evaluation leaves a shared deferred materialization immediately. The
    /// underlying work is cancelled only when its last consumer leaves; it cannot publish an
    /// abandoned body. Source-processing cancellation remains authoritative when both tokens
    /// are cancelled during materialization. An evaluation whose own thread is running that
    /// work (a synchronously completing <see cref="DownloadCode"/>, or the front-end passes
    /// over the downloaded module) returns when the work next observes cancellation, suspends,
    /// or ends; if it was the last consumer, its cancellation has already cancelled the work.</para>
    /// <para>Requested cancellation escapes as
    /// <see cref="OperationCanceledException"/> carrying this token — never a KatLang
    /// diagnostic, and never a retained resource-limit value, so a cancelled run does
    /// not continue. An uncancelled token changes no result, no diagnostic, and no
    /// limit verdict.</para>
    /// </summary>
    public CancellationToken EvaluationCancellationToken { get; init; }

    /// <summary>
    /// Optional set of allowed hosts for source-written load targets. KatLang validates
    /// every load target — in the program, in loaded modules at any depth, and in modules a
    /// conditional branch loads when selected — against this set BEFORE passing it to
    /// <see cref="DownloadCode"/>; a refused target never reaches the delegate. Defaults to
    /// <c>katlang.org</c> only. A host that means to admit every host sets
    /// <see cref="AllowAnyHost"/> instead of a list; the two cannot be combined.
    /// <para><b>Matching.</b> An entry is a bare host: a DNS name or an IP literal (IPv6 with
    /// or without brackets). A DNS entry admits that name and every subdomain of it, by whole
    /// labels (<c>sub.ex.com</c> under <c>ex.com</c>; never <c>notex.com</c> or
    /// <c>ex.com.evil.net</c>); an IP entry admits exactly that address. Both sides are compared
    /// in canonical form: DNS names in their lower-case ASCII (IDNA) form, so letter case and
    /// the Unicode and punycode spellings of one name match, and a name with no valid IDNA form
    /// is refused as an invalid URL; IP literals in canonical text (<c>127.1</c> is
    /// <c>127.0.0.1</c>). A trailing dot is significant (<c>ex.com.</c> is admitted only by an
    /// entry spelled with it). The PORT is not part of the match: any port of an allowed host
    /// is admitted. Targets must also use <c>https</c> and carry no user information.</para>
    /// <para><b>Not a network-access policy.</b> The set restricts the host name written in
    /// source. KatLang does not observe what the downloader does with the URL — redirects, DNS
    /// answers (a name can resolve to a loopback or private address), proxies — so it is not an
    /// SSRF defense on its own: redirect, address, and every other transport policy belong to
    /// the host-supplied downloader.</para>
    /// <para><b>Entries.</b> Entries are trimmed; a null, empty, or whitespace-only entry is
    /// rejected with <see cref="ArgumentException"/> at the parse/run entry point before
    /// anything is processed. An entry that is not a bare host (a URL, <c>host:port</c>, a
    /// wildcard) admits nothing; no entry admits every host
    /// (<see cref="AllowAnyHost"/> is the only way to do that).</para>
    /// <para>The sequence is enumerated ONCE, when the options object is initialized, into a
    /// snapshot this property then returns: later changes to the caller's collection do not
    /// reach the options, so one options object shared by concurrent runs can never be
    /// observed mid-change — and nothing a program or its modules do can change it. Enumeration
    /// exceptions escape the initializer. The snapshot keeps the original strings; entry-point
    /// validation trims them and matching compares canonical forms.</para>
    /// </summary>
    public IEnumerable<string>? AllowedHosts
    {
        get => _allowedHosts;
        init => _allowedHosts = value is null ? null : SafeReadOnlyCollection.Snapshot(value);
    }

    /// <summary>
    /// When <c>true</c>, source-written load targets may name ANY host: KatLang applies no
    /// allow-list, and hands <see cref="DownloadCode"/> every target that passes its other
    /// checks. Default <c>false</c>, which keeps <see cref="AllowedHosts"/> in force
    /// (<c>katlang.org</c> and its subdomains when no list is set), so a host that does not set
    /// this option behaves exactly as before.
    /// <para><b>What stays checked.</b> Only the host comparison is lifted. A target must still
    /// be an absolute <c>https</c> URL without user information whose host is a DNS name with a
    /// valid IDNA form or an IP literal (an IPv6 zone index is refused); anything else is
    /// refused before the delegate is invoked, exactly as under a list. The delegate still
    /// receives ONE canonical URL per module, which stays the module's identity, and the same
    /// rule holds at every depth: nested modules and modules a conditional branch loads when
    /// selected.</para>
    /// <para><b>This is the only way to admit every host.</b> No entry of
    /// <see cref="AllowedHosts"/> does it: an entry is a bare host, and a wildcard such as
    /// <c>*</c> or <c>*.example.com</c> admits nothing.</para>
    /// <para><b>Not a network-access policy.</b> As with <see cref="AllowedHosts"/>, KatLang
    /// sees only the host name written in source, never what it resolves to or redirects to.
    /// With this option the name is no longer restricted either, so the downloader is the ONLY
    /// barrier between a program and the network it runs in: a program can name a loopback,
    /// private, or link-local address, or an internal host name. Set this option only together
    /// with a downloader that resolves the host itself, refuses every address it must not
    /// reach, connects only to an address it checked, refuses redirects, and bounds time and
    /// response size.</para>
    /// <para><b>Capabilities.</b> Loaded source runs with every <see cref="HostOperations"/>
    /// member the run registers. Admitting every host means running code from anyone who can
    /// make a program load a URL, so register no host operation such code must not call.</para>
    /// <para><b>Together with a list.</b> A list restricts hosts and this option lifts the
    /// restriction, so setting both is a contradiction and is never resolved silently: the
    /// parse/run entry point rejects an options object with this option set and a non-null
    /// <see cref="AllowedHosts"/> with <see cref="ArgumentException"/> before anything is
    /// processed. The pair is checked there, not in the init accessors, so the order in which
    /// the two properties are initialized never matters.</para>
    /// <para>Like every member, this is immutable configuration: nothing a program or its
    /// modules do can change it, and it is safe to share across concurrent runs.</para>
    /// </summary>
    public bool AllowAnyHost { get; init; }

    /// <summary>
    /// The two host-admission settings as initialized, for the options boundary that validates
    /// them together (<see cref="FrontEndPipeline.NormalizeHostAdmission"/>).
    /// </summary>
    internal ModuleLoadTarget.ModuleHostAdmission HostAdmission => new(_allowedHosts, AllowAnyHost);

    /// <summary>
    /// Optional host operations exposed to the program as ambient callables (resolved
    /// like the built-in <c>Math</c> members; program-defined properties shadow them).
    /// The names resolve during front-end parameter detection too, so referencing an
    /// operation never turns it into an implicit parameter. Each operation receives the
    /// evaluated argument values and <see cref="EvaluationCancellationToken"/>, and its
    /// exceptions propagate to the host unchanged — see <see cref="HostOperation"/> for
    /// the full contract.
    /// <para>A set containing an ASYNCHRONOUS operation requires the asynchronous entry
    /// points (<see cref="KatLangEngine.RunAsync"/> and the async conveniences), where
    /// an incomplete host awaitable genuinely suspends evaluation and resumes it on
    /// completion; synchronous entry points reject such a configuration with
    /// <see cref="InvalidOperationException"/> before evaluating anything. Synchronous
    /// operations work on every entry point and never by themselves take a run off
    /// <c>RunAsync</c>'s synchronous fast path.</para>
    /// <para>Like <see cref="EvaluationLimits"/>, this is immutable configuration and
    /// safe to share across concurrent and sequential runs — all run state lives in
    /// run-scoped evaluator structures.</para>
    /// </summary>
    public HostOperations? HostOperations { get; init; }

    /// <summary>
    /// Optional seed for KatLang's random operations — <c>Math.Random</c> / <c>random</c>
    /// and <c>Math.RandomInt</c> / <c>randomInt</c>. <c>null</c> (the default) keeps
    /// evaluation UNSEEDED and nondeterministic: every run draws from fresh entropy.
    /// Any <see cref="long"/> value is a valid seed — <c>0</c>, negative values,
    /// <see cref="long.MinValue"/>, and <see cref="long.MaxValue"/> included — and every
    /// distinct value names a distinct stream (<c>-5</c> and <c>5</c> differ; the seed's
    /// bit pattern is used as-is, never folded, hashed, or truncated).
    /// <para><b>Reproducibility contract.</b> For a given KatLang version: the same program
    /// (loaded module contents and the root's own <c>MinDecimalPlaces</c> and
    /// <c>MaxDecimalPlaces</c> properties, which <see cref="KatLangEngine"/> automatically reads in
    /// that order after the whole output passes export, whatever the host settings are, included), the same seed, and the
    /// same semantically executed KatLang
    /// path produce the same random values on every supported platform. A
    /// <see cref="MinDecimalPlaces"/> or <see cref="MaxDecimalPlaces"/> host setting is never
    /// evaluated and draws nothing, so configuring one changes no random value. Both random
    /// operations, in every spelling, consume ONE run-scoped stream in actual evaluation
    /// order, so the values depend on which random calls execute and in what order —
    /// removing an earlier random call generally changes every later value (a call can
    /// consume a variable number of raw words), and the ordinary evaluation rules
    /// (explicit spreads at supply formation, then supplied arguments in the order they are
    /// first demanded — an undemanded argument never draws; lazy <c>if</c> branches, the
    /// zero-argument property cache,
    /// explicit <c>A()</c> re-evaluation) decide which calls execute. Synchronous versus
    /// asynchronous entry points, optimizer strategies, and unrelated
    /// <see cref="EvaluationLimits"/> settings that do not change the program's actual
    /// control flow never alter the stream. A limit the run actually reaches ends the run
    /// (every resource-limit failure is terminal), so a tighter limit can make a seeded run
    /// fail, but a seeded run that succeeds has made exactly the draws of the same run under
    /// no limit — a limit never shifts the stream of a successful run, and a limit the run
    /// does not reach changes nothing about it. Host-operation results are the host's
    /// responsibility and outside this guarantee. The exact stream may change in a future
    /// KatLang version when the generator, a sampling algorithm, or evaluation semantics
    /// deliberately change (release-noted); it is NOT promised across versions, and
    /// KatLang randomness is not cryptographically secure. The internal generator contract
    /// is documented in <c>docs/design/seeded-randomness-2026-09.md</c>.</para>
    /// <para><b>Lifetime.</b> This is immutable configuration, safe to share across
    /// concurrent and sequential runs — no generator state lives here. Each evaluation
    /// creates its own fresh stream from the seed: reusing one options object for
    /// sequential runs replays the stream from its beginning every time, and concurrent
    /// runs sharing one options object get independent stream instances initialized from
    /// the same seed. The direct <see cref="Evaluator.Run(Expr, EvaluationLimits?, long?, CancellationToken)"/>
    /// family accepts the same seed with the same semantics.</para>
    /// <para><see cref="Parser.Parse(string, RunOptions?)"/> and <see cref="Parser.ParseAsync"/>
    /// ignore this property: seeding is evaluation-only configuration with no effect on
    /// parsing, module loading, elaboration, or editor semantics.</para>
    /// </summary>
    public long? RandomSeed { get; init; }

    /// <summary>
    /// Optional HOST MINIMUM of displayed decimal places: the fewest digits shown after the
    /// decimal point — an integer from <c>0</c> through <see cref="DecimalPlacesLimit"/>, or
    /// <c>null</c> (the default) for no host minimum. A number with fewer places is padded with
    /// zeros (<c>10</c> shows as <c>10.00</c> under a minimum of 2, integers included). <c>0</c> is
    /// a real setting, distinct from <c>null</c>: it pads nothing, but like every present setting
    /// it selects the numeric display below, which removes stored trailing zeros (<c>2.5000</c>
    /// shows as <c>2.5</c>).
    /// <para><b>Composition.</b> A program root's own <c>MinDecimalPlaces</c> property is the
    /// run's SOURCE minimum; this is the HOST minimum. The two compose by their MINIMUM, exactly
    /// like the two maximums (<see cref="MaxDecimalPlaces"/>): neither present — no minimum; one
    /// present — its value; both — the smaller. Neither origin overrides the other, and a host
    /// setting never replaces, suppresses, or excuses a source one: a declared root
    /// <c>MinDecimalPlaces</c> is still evaluated and validated with any host setting configured,
    /// so an invalid or failing one still fails the run with its own error.</para>
    /// <para><b>Independent of the maximum.</b> Neither setting supplies a value for the other.
    /// With only a minimum set there is no maximum, so nothing is rounded (a minimum of 2 shows
    /// <c>1.234567</c> as <c>1.234567</c>); with only a maximum set nothing is padded. A fixed
    /// number of places is written by setting both to the same value (2 and 2 show
    /// <c>1.234567</c> as <c>1.23</c> and <c>10</c> as <c>10.00</c>).</para>
    /// <para><b>Consistency.</b> A minimum above a maximum is an error, never repaired by
    /// clamping, swapping, or dropping a value. An init accessor sees ONE property at a time, so
    /// it cannot judge a pair that is still being assembled — replacing an earlier pair (1, 3)
    /// with (5, 7) one property after the other passes through (5, 3). The PAIR is therefore
    /// checked where a run begins, not here: <see cref="KatLangEngine.Run(string, RunOptions?)"/>
    /// and <see cref="KatLangEngine.RunAsync(string, RunOptions?)"/> reject an options object whose
    /// minimum exceeds its maximum with <see cref="ArgumentException"/> before parsing or
    /// evaluation (never as a source diagnostic), so the order in which the two properties are
    /// initialized never matters and a valid final state never throws. A program's
    /// own inconsistent pair, and an effective pair that conflicts only across origins (a program
    /// declaring only <c>MinDecimalPlaces = 4</c>, run with a host maximum of 2), are the run's
    /// <see cref="RunResult.EvalFailure"/> (<see cref="KatLangErrorCode.IllegalInEval"/>).</para>
    /// <para><b>Display only.</b> With at least one effective setting present, a finite number is
    /// rounded to the effective maximum when there is one (midpoints away from zero), written
    /// positionally with the fewest fractional digits that represent it exactly, and padded with
    /// zeros up to the effective minimum; it has no decimal point when it has no fractional digits,
    /// and keeps its sign — also a zero, and a value that rounds to zero. <c>NaN</c>,
    /// <c>Infinity</c> and <c>-Infinity</c> keep their canonical spellings. With no setting from
    /// any origin, display is canonical: a number's stored digits, trailing zeros included. Nothing
    /// else changes: stored values and their Decimal128 representations, <c>.string</c>,
    /// calculations, comparisons, cached property values, callbacks, control flow,
    /// <see cref="RunResult.Success.Value"/>, its numeric projection
    /// (<see cref="RunResult.Success.TryGetHostAtoms"/>), and
    /// diagnostics are unchanged. The run's result carries its settings, so every rendering
    /// surface of that result agrees under the same display-length bound:
    /// <see cref="RunResult.ToDisplayString"/> and <see cref="RunResult.RenderDisplay"/>, and every
    /// <see cref="Formatting.OutputFormatter"/> — built-in or custom, through
    /// <see cref="Formatting.BoundedOutputWriter.AppendAtom"/>.</para>
    /// <para><b>Host configuration, not a property.</b> Nothing is injected into the program.
    /// The setting is not a KatLang declaration, so name resolution, shadowing, collisions,
    /// source spans, diagnostics, and editor tooling see the program exactly as written
    /// (<see cref="Parser.Parse(string, RunOptions?)"/> and <see cref="Parser.ParseAsync"/>
    /// ignore this property; a program reading an undeclared <c>MinDecimalPlaces</c> never sees
    /// it), and it is never evaluated: it consumes no evaluation budget, draws no random
    /// value, invokes no host operation, adds no cancellation checkpoint, and creates no
    /// zero-argument property cache entry. A declared root <c>MinDecimalPlaces</c> or
    /// <c>MaxDecimalPlaces</c> property is read automatically after the whole output passes
    /// export, the minimum first, under the same run budget, random stream, cancellation token, and
    /// property cache — whether or not a host setting is configured.</para>
    /// <para>This is immutable configuration, safe to share across concurrent and sequential
    /// runs; no run's own property ever changes it.</para>
    /// </summary>
    /// <exception cref="ArgumentOutOfRangeException">
    /// The value is negative or greater than <see cref="DecimalPlacesLimit"/>. It is thrown
    /// when the options object is initialized, so an out-of-range setting never reaches a
    /// synchronous or asynchronous entry point.
    /// </exception>
    public int? MinDecimalPlaces
    {
        get => _minDecimalPlaces;
        init
        {
            ThrowIfDecimalPlacesOutOfRange(value, nameof(MinDecimalPlaces));
            _minDecimalPlaces = value;
        }
    }

    /// <summary>
    /// Optional HOST MAXIMUM of displayed decimal places: the most digits shown after the decimal
    /// point — an integer from <c>0</c> through <see cref="DecimalPlacesLimit"/>, or <c>null</c>
    /// (the default) for no host maximum. A number with more places is rounded, midpoints away
    /// from zero. <c>0</c> is a real setting — no digits after the decimal point, so <c>2.5</c>
    /// shows as <c>3</c> — distinct from <c>null</c>, which imposes no limit and never means zero
    /// places; and <see cref="DecimalPlacesLimit"/> is not "no maximum" either, because every
    /// present setting selects the numeric display that removes stored trailing zeros.
    /// <para><b>Composition.</b> A program root's own <c>MaxDecimalPlaces</c> property is the
    /// run's SOURCE maximum; this is the HOST maximum. Both have the same role and compose by their
    /// minimum:
    /// <list type="bullet">
    ///   <item>neither present — no maximum, nothing is rounded;</item>
    ///   <item>only the source maximum — its value;</item>
    ///   <item>only this host maximum — this value;</item>
    ///   <item>both — the smaller of the two (source <c>7</c> with host <c>5</c> shows at most 5
    ///   places; source <c>5</c> with host <c>7</c> shows at most 5 places).</item>
    /// </list>
    /// The host maximum never replaces, suppresses, or excuses the source one.</para>
    /// <para>Everything else — independence from the minimum, the pair's consistency and where it
    /// is checked, the display rule, and the fact that this is host configuration and never a
    /// binding — is stated once on <see cref="MinDecimalPlaces"/> and holds here unchanged.</para>
    /// </summary>
    /// <exception cref="ArgumentOutOfRangeException">
    /// The value is negative or greater than <see cref="DecimalPlacesLimit"/>. It is thrown
    /// when the options object is initialized, so an out-of-range setting never reaches a
    /// synchronous or asynchronous entry point.
    /// </exception>
    public int? MaxDecimalPlaces
    {
        get => _maxDecimalPlaces;
        init
        {
            ThrowIfDecimalPlacesOutOfRange(value, nameof(MaxDecimalPlaces));
            _maxDecimalPlaces = value;
        }
    }

    /// <summary>
    /// The ONE range check of a host decimal-places value (<c>null</c> or <c>0</c> through
    /// <see cref="DecimalPlacesLimit"/>), shared by the two init accessors and
    /// <see cref="RunResult.WithHostDecimalPlaces"/>: rejected, never clamped.
    /// </summary>
    internal static void ThrowIfDecimalPlacesOutOfRange(int? value, string paramName)
    {
        if (value is < 0 or > DecimalPlacesLimit)
        {
            throw new ArgumentOutOfRangeException(
                paramName,
                value,
                $"A decimal-places setting must be between 0 and {DecimalPlacesLimit}.");
        }
    }

    /// <summary>
    /// The ONE pair check of the host decimal-places settings, shared by the engine entry points
    /// and <see cref="RunResult.WithHostDecimalPlaces"/>: a host minimum above the host maximum is
    /// a host argument error, never repaired and never a source diagnostic. An absent setting
    /// conflicts with nothing.
    /// </summary>
    internal static void ThrowIfHostDecimalPlacesConflict(int? min, int? max, string paramName)
    {
        if (min > max)
        {
            throw new ArgumentException(
                $"The host minimum of displayed decimal places ({min}) must not exceed the host maximum ({max}).",
                paramName);
        }
    }

    /// <summary>
    /// Optional deterministic evaluation resource limits. When null,
    /// <see cref="KatLang.EvaluationLimits.Default"/> applies: hard depth, per-collection,
    /// per-string, and returned-display ceilings are enforced; step and cumulative
    /// materialization budgets remain optional.
    /// <para>Limits observe a run; they never choose how it runs: a limit the run does not
    /// reach changes nothing about it — its value, effects, accounting, and evaluation
    /// strategy included (see <see cref="KatLang.EvaluationLimits"/>).</para>
    /// <para>These are immutable configuration and safe to share across runs — the
    /// mutable counters live in run-scoped evaluation state, so every run starts
    /// fresh.</para>
    /// </summary>
    public EvaluationLimits? EvaluationLimits { get; init; }

    /// <summary>
    /// Optional host-runtime limits on the source text and module graph consumed BEFORE
    /// evaluation. When null, <see cref="KatLang.SourceProcessingLimits.Default"/> applies:
    /// always-active per-source length, import depth, aggregate source, module-download, and
    /// diagnostic-count ceilings are enforced. These bound parsing and module loading — including a deferred
    /// branch's modules loaded when evaluation selects it, which draw on the same budget —
    /// never evaluation (<see cref="EvaluationLimits"/> owns that), and are immutable
    /// configuration safe to share across concurrent runs — the counters live in run-scoped
    /// processing state.
    /// </summary>
    public SourceProcessingLimits? SourceProcessingLimits { get; init; }

    /// <summary>
    /// When <c>true</c>, the run additionally captures the values its ordinary evaluation
    /// PUBLISHED in the zero-argument property cache for source-declared ROOT properties, and
    /// returns them as <see cref="RunResult.PropertyObservations"/> (default <c>false</c>: no
    /// capture and a <c>null</c> snapshot).
    /// <para><b>Passive.</b> Capturing never causes evaluation: an unused property stays
    /// unevaluated and has no observation. Values, errors, evaluation order, host effects, random
    /// draws, resource accounting, cancellation points, and the evaluation strategy are exactly
    /// those of the same run without capture.</para>
    /// <para><b>Scope.</b> One observation per published root property — the outermost successful
    /// qualifying evaluation (a property-style read, or an explicit zero-supply call <c>A()</c> that
    /// found the entry empty), which every later bare read reuses. It is the ESTABLISHED value: a
    /// later explicit call is fresh and never replaces it, so it adds no observation. Re-entrant
    /// evaluations, nested and imported declarations, and synthetic source-less bindings are not
    /// observed. This is not expression tracing or a calculation history: absence of an
    /// observation is not proof that a property was never calculated.</para>
    /// <para><b>Partial runs.</b> An <see cref="RunResult.EvalFailure"/> carries the values
    /// published before the failure; its errors are unchanged. Cancellation still propagates as
    /// <see cref="OperationCanceledException"/>, so no snapshot is returned.</para>
    /// <para><b>Export safety.</b> Published lists contain completed items. A call reference
    /// or argument view at any depth makes the observation
    /// <see cref="PropertyValueStatus.Withheld"/>.</para>
    /// </summary>
    public bool ObservePropertyValues { get; init; }
}
