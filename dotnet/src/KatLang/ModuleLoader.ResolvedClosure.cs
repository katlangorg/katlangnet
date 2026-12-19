using System.Collections.Immutable;
using System.Numerics;

namespace KatLang;

/// <summary>
/// The DISTINCT RESOLVED CLOSURE of a completed module view: what a cache-hit splice of that view
/// charges against <see cref="SourceProcessingLimits.MaxAggregateSourceLength"/> (owner decision of
/// 2026-11-30, option C′ of <c>docs/design/splice-charge-owner-decision-brief-2026-11.md</c>; C#
/// host resource policy, no Lean counterpart).
/// </summary>
internal sealed partial class ModuleLoader
{
    // The accepted source length (UTF-16 code units) and the canonical URL of every module this
    // loader has cached, by CLOSURE ORDINAL: the position of its cache commit. An ordinal is
    // assigned only by a commit, and every commit follows one downloader invocation, so there are
    // at most MaxModuleCount of them. The URLs serve the test-observable projection only.
    private readonly List<int> _resolvedModuleSourceLengths = [];
    private readonly List<string> _resolvedModuleUrls = [];

    /// <summary>
    /// The closure words every <see cref="ResolvedModuleClosure.Builder.Add"/> has read over this
    /// loader's lifetime: a test-observable work count, never a decision input.
    /// </summary>
    internal long ResolvedClosureUnionWords { get; private set; }

    /// <summary>
    /// The closure words this loader's cache entries retain, all modules together: a
    /// test-observable storage count, never a decision input.
    /// </summary>
    internal long ResolvedClosureRetainedWords { get; private set; }

    /// <summary>
    /// What the next cache-hit splice of the canonical module URL <paramref name="moduleUrl"/>
    /// charges — the source length of its distinct resolved closure — or null when the loader has
    /// not cached it. Test-observable, never a decision input.
    /// </summary>
    internal int? SpliceChargeOf(string moduleUrl)
        => _cache.TryGetValue(moduleUrl, out var cached) ? cached.Closure.SourceLength : null;

    /// <summary>
    /// The canonical URLs of the distinct resolved closure of <paramref name="moduleUrl"/>, in
    /// cache-commit order (the module itself last), or a default array when the loader has not
    /// cached it. Test-observable, never a decision input.
    /// </summary>
    internal ImmutableArray<string> ResolvedClosureOf(string moduleUrl)
    {
        if (!_cache.TryGetValue(moduleUrl, out var cached))
            return default;

        var urls = ImmutableArray.CreateBuilder<string>();
        cached.Closure.CopyMembersTo(urls, _resolvedModuleUrls);
        return urls.ToImmutable();
    }

    /// <summary>
    /// Completes the closure of the module a fetch is about to cache: assigns the module its
    /// closure ordinal, records its accepted source length under it, and seals what its walk
    /// frame's builder gathered. A synchronous leaf of <see cref="FetchAndSpliceAsync"/>.
    /// </summary>
    private ResolvedModuleClosure CompleteResolvedClosure(string moduleUrl, ResolvedModuleClosure.Builder walk, int sourceLength)
    {
        var ordinal = _resolvedModuleSourceLengths.Count;
        _resolvedModuleSourceLengths.Add(sourceLength);
        _resolvedModuleUrls.Add(moduleUrl);
        var closure = walk.Complete(ordinal, sourceLength);
        ResolvedClosureRetainedWords += closure.WordCount;
        return closure;
    }

    /// <summary>
    /// The set of modules one completed module view resolved, and the source it charges when the
    /// view is spliced again.
    ///
    /// <para><b>Contract.</b> A successfully cached module's closure holds its own canonical URL
    /// and the union of the closures of the modules ACTUALLY SPLICED while its cached view was
    /// built: a module its walk fetched, elaborated and spliced, and a module its walk spliced
    /// from the cache. Each canonical URL is a member once, however many load sites and import
    /// paths reach it, and two distinct canonical URLs are two members even when they serve
    /// identical text. <see cref="SourceLength"/> is the sum, over the members, of the source
    /// length each was accepted for parsing with, in UTF-16 code units.</para>
    ///
    /// <para><b>What is not a member.</b> A load the walk never performed: one written in a
    /// deferred clause branch, whether or not another part of the program has already loaded that
    /// URL, and whether or not the branch is materialized later (a materialization charges its own
    /// loads to its own ledger and never changes a cached closure). That is why the closure is
    /// gathered from the splices and not read from <see cref="CachedModule.LoadTargets"/>, which
    /// can grow when a branch publishes its imports for the load-cycle check.</para>
    ///
    /// <para><b>Representation and cost.</b> Members are closure ordinals (cache-commit positions),
    /// kept as a bit set of one 64-bit word per 64 ordinals up to the module's own. A module's
    /// dependencies have already been cached when its own ordinal is assigned, so its set has
    /// <c>ordinal / 64 + 1</c> words: at most four at the supported
    /// <see cref="SourceProcessingLimits.MaxSupportedModuleCount"/> of 256, and at most 640 words
    /// (5 KB) for all the closures of one loader (<see cref="ResolvedClosureRetainedWords"/>). A
    /// union reads the spliced closure's words once and adds each new member's length once
    /// (<see cref="ResolvedClosureUnionWords"/>), so building one closure costs its walk's splice
    /// sites times those words plus its member count. Reserving a cache hit's charge reads
    /// <see cref="SourceLength"/> in constant time. A hit inside a module under construction also
    /// contributes one union to that enclosing module. These costs are bounded by the module count and by
    /// the load sites the accepted source can write, never by the number of import paths. The
    /// sets are immutable and never shared between modules: a module always adds its own ordinal,
    /// and at four words sharing would cost more than it saves.</para>
    /// </summary>
    internal sealed class ResolvedModuleClosure
    {
        private readonly ulong[] _members;

        private ResolvedModuleClosure(ulong[] members, int sourceLength)
        {
            _members = members;
            SourceLength = sourceLength;
        }

        /// <summary>
        /// The accepted source of the closure's distinct modules, the module itself included, in
        /// UTF-16 code units: the charge of one cache-hit splice.
        /// </summary>
        internal int SourceLength { get; }

        /// <summary>The 64-bit words this closure retains.</summary>
        internal int WordCount => _members.Length;

        /// <summary>Appends the members' URLs in ordinal order (the test-observable projection).</summary>
        internal void CopyMembersTo(ImmutableArray<string>.Builder urls, List<string> urlsByOrdinal)
        {
            for (var word = 0; word < _members.Length; word++)
            {
                for (var remaining = _members[word]; remaining != 0; remaining &= remaining - 1)
                    urls.Add(urlsByOrdinal[(word << 6) + BitOperations.TrailingZeroCount(remaining)]);
            }
        }

        /// <summary>
        /// The closure one module walk frame gathers while its view is built: created with the
        /// frame's splice ledger (<see cref="SpliceLedger.Closure"/>), fed by every module the
        /// frame splices, and sealed by <see cref="Complete"/> when the module is cached. A frame
        /// that is not cached — a failed or cancelled fetch — drops its builder with its ledger,
        /// so nothing of an abandoned walk reaches a closure; the retried fetch starts a new one.
        /// </summary>
        internal sealed class Builder(ModuleLoader loader)
        {
            private ulong[] _members = [];
            private long _sourceLength;

            /// <summary>
            /// Unites <paramref name="spliced"/> — the closure of a module this frame has just
            /// spliced — into the frame's closure. A member already present adds nothing, so a
            /// module reached by several of the frame's load sites or import paths counts once.
            /// </summary>
            internal void Add(ResolvedModuleClosure spliced)
            {
                var words = spliced._members;
                if (_members.Length < words.Length)
                    Array.Resize(ref _members, words.Length);

                loader.ResolvedClosureUnionWords += words.Length;
                for (var word = 0; word < words.Length; word++)
                {
                    var added = words[word] & ~_members[word];
                    if (added == 0)
                        continue;

                    _members[word] |= added;
                    for (; added != 0; added &= added - 1)
                        _sourceLength += loader._resolvedModuleSourceLengths[(word << 6) + BitOperations.TrailingZeroCount(added)];
                }
            }

            /// <summary>
            /// Seals the closure of the module with closure ordinal <paramref name="ordinal"/> and
            /// accepted source length <paramref name="sourceLength"/>: what the frame gathered plus
            /// the module itself.
            /// </summary>
            internal ResolvedModuleClosure Complete(int ordinal, int sourceLength)
            {
                var members = new ulong[(ordinal >> 6) + 1];
                if (_members.Length > members.Length)
                    throw new InvalidOperationException(
                        "Internal error: a module's resolved closure holds a module that was cached after it.");

                _members.CopyTo(members, 0);
                members[ordinal >> 6] |= 1UL << (ordinal & 63);
                return new ResolvedModuleClosure(members, checked((int)(_sourceLength + sourceLength)));
            }
        }
    }
}
