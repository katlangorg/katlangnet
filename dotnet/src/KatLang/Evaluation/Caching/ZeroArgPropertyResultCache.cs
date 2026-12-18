using System.Runtime.CompilerServices;

namespace KatLang.Evaluation.Caching;

/// <summary>
/// The DECLARING OWNER of a zero-argument property binding, from which its cache key's owner
/// identity is computed (CACHE-OWNER-D3, owner decisions O-2/O-3, October 23 2026). Exactly one of:
/// <list type="bullet">
///   <item>an evaluator-owned declaration (<see cref="Algorithm"/>) — identified structurally by
///   <see cref="StructuralOwnerIdentity.FromPropertyOwner"/>, so rebuilt owners over one resolving
///   scope keep sharing an entry, while every ownerless host ANCESTOR on its chain still counts as
///   that host object by reference (HOST-NESTED-1);</item>
///   <item>an OWNERLESS host-built <see cref="ScopeCtx"/> level (its internal <c>Owner</c> is null:
///   a host scope kept as the parent of an opened inline block) — identified by the REFERENCE of
///   that very scope object. The evaluator never copies a host level during a run, so every read
///   through it names the same object, while two independently constructed host scopes — even
///   structurally equal ones, or ones sharing a property or a property list, or a record
///   <c>with</c> copy — stay two owners. <see cref="ScopeCtx"/>'s record (structural) equality is
///   never consulted: the key comparer compares every non-<see cref="StructuralOwnerIdentity"/>
///   owner identity with <see cref="object.ReferenceEquals"/> and hashes it with
///   <see cref="RuntimeHelpers.GetHashCode"/>.</item>
/// </list>
/// One reference wide, so carrying it costs no more than the former nullable owner. Its own
/// equality is likewise by reference (never a structural record comparison).
/// </summary>
internal readonly struct PropertyDeclaringOwner : IEquatable<PropertyDeclaringOwner>
{
    // An Algorithm (evaluator-owned declaration) or a ScopeCtx (ownerless host level); never null
    // for a constructed value.
    private readonly object _owner;

    private PropertyDeclaringOwner(object owner) => _owner = owner;

    public static implicit operator PropertyDeclaringOwner(Algorithm owner)
        => new(owner ?? throw new ArgumentNullException(nameof(owner)));

    /// <summary>
    /// The declaring owner of a property found in the scope level <paramref name="level"/>: the
    /// level's evaluator owner when it has one, otherwise the ownerless host level itself.
    /// </summary>
    internal static PropertyDeclaringOwner OfLevel(ScopeCtx level)
        => level.Owner is { } owner ? new(owner) : new(level);

    /// <summary>The evaluator-owned declaration, or <c>null</c> for an ownerless host level.</summary>
    internal Algorithm? Algorithm => _owner as Algorithm;

    /// <summary>The ownerless host-built declaring level, or <c>null</c> for an evaluator-owned declaration.</summary>
    internal ScopeCtx? HostScope => _owner as ScopeCtx;

    /// <summary>The owner component of the cache key: structural for an evaluator owner, the host level by reference.</summary>
    internal object CacheIdentity => _owner switch
    {
        Algorithm owner => StructuralOwnerIdentity.FromPropertyOwner(owner),
        ScopeCtx hostScope => hostScope,
        _ => throw new InvalidOperationException("A zero-argument property execution must name its declaring owner."),
    };

    /// <summary>
    /// The same owner-key construction over a WIRED scope view. Its original owner supplies the
    /// declaration, while the view supplies the current lists and parent chain: a rebuilt level can
    /// keep its owner while replacing its parent. Host levels retain their own object identity.
    /// </summary>
    internal static object CacheIdentityOfLevel(ScopeCtx level)
        => level.Owner is not null ? StructuralOwnerIdentity.FromPropertyScope(level) : level;

    public bool Equals(PropertyDeclaringOwner other) => ReferenceEquals(_owner, other._owner);

    public override bool Equals(object? obj) => obj is PropertyDeclaringOwner other && Equals(other);

    public override int GetHashCode() => RuntimeHelpers.GetHashCode(_owner);
}

internal readonly record struct ZeroArgPropertyExecution(
    PropertyDeclaringOwner Owner,
    Property Binding,
    ZeroArgPropertyAccessKind AccessKind,
    object ValueEnvironmentIdentity,
    object RunIdentity)
{
    internal ScopeCtx? DeclaringScope { get; init; }
}

internal readonly record struct ZeroArgPropertyResult(
    Result Value,
    int EmittedCount);

internal interface IZeroArgPropertyResultCache
{
    EvalResult<ZeroArgPropertyResult> GetOrEvaluate(
        ZeroArgPropertyExecution execution,
        Func<EvalResult<ZeroArgPropertyResult>> evaluate);

    /// <summary>
    /// A qualifying explicit zero-supply INVOCATION of the property (CACHE-PUB-1, owner decision
    /// October 22 2026): <paramref name="evaluate"/> — the invocation's own fresh execution, whose
    /// result is the PROPERTY-LEVEL counted output — ALWAYS runs (an established entry never
    /// satisfies an invocation and is never replaced), and on an empty entry the invocation
    /// participates in the ONE publication law (<see cref="ZeroArgPropertyPublications.Invoke"/>):
    /// as the key's outermost owner its success establishes the entry a later property-style read
    /// reuses. There is deliberately no default: the cache OWNS the publication law, so a cache that
    /// stores reads must publish owning invocations exactly as <see cref="ZeroArgPropertyPublications"/>
    /// does, and only a cache that stores nothing (<see cref="UncachedZeroArgPropertyResultCache"/>)
    /// simply executes.
    /// </summary>
    EvalResult<ZeroArgPropertyResult> Invoke(
        ZeroArgPropertyExecution execution,
        Func<EvalResult<ZeroArgPropertyResult>> evaluate);

    /// <summary>
    /// PUBLICATION PROVENANCE of a read (DECON-CACHE-2, October 2026): whether a property-style read of
    /// <paramref name="key"/> issued NOW is guaranteed to obtain the value this cache has published or
    /// will publish for the key — never a re-entrant intermediate (Q-37) and never a value the cache does
    /// not retain. Non-evaluating, charge-free and side-effect-free. The deconstruction shared bind
    /// (<see cref="RunScopedDeconstructionBindingCache"/>) stores a bind only when the source read that
    /// supplies it qualifies. The default is the conservative <c>false</c>: a cache that does not state
    /// its publication law (or stores nothing, <see cref="UncachedZeroArgPropertyResultCache"/>) never
    /// lets a group's targets share a bind, so each target executes its ordinary bind.
    /// </summary>
    bool ReadObtainsPublishedValue(ZeroArgPropertyCacheKey key) => false;

    /// <summary>
    /// THE TWINS' VIEW of a synchronous run's cache (single-thread fold progress, November 2026): the
    /// asynchronous members the twin family awaits at every property access, over THIS cache's own store,
    /// publication law and statistics, for a synchronous run whose long <c>reduce</c> fold continues on the
    /// heap through the twins (<c>FoldTrampoline</c>). It is no cache of its own: it serves and publishes the
    /// entries the synchronous members serve and publish, in the run's one evaluation order, so a key read
    /// by both families of one run has one entry and one owner. It is never handed to a run entry point, so
    /// it decides no route. <c>null</c> (the default) for a cache that offers none — a host-built cache: a
    /// run with such a cache keeps every fold on the host stack.
    /// </summary>
    IAsyncZeroArgPropertyResultCache? TwinView => null;
}

/// <summary>
/// PASSIVE OBSERVER of the zero-argument property publications a PLANNED LOOP makes in its own
/// storage (KL-06 F01, owner decision Option A, November 21 2026).
/// <para><b>What a publication is.</b> A zero-argument property is published when it first
/// establishes a reusable value in its owning invocation. On the generic strategy that is a store of
/// the run's cache (<see cref="ZeroArgPropertyPublications"/>). A planned loop keeps the value of a
/// planned step property in the round's frame slot instead (<c>LoopRunFrame.EstablishTempSlot</c>) and
/// never asks the cache. A loop round is an actual call of the step, so the first store of a slot in
/// a round is the same publication: an exported and a local-only property alike, established by a
/// bare read or by a qualifying zero-supply call that found the slot empty (CACHE-PUB-1). A later
/// read of the slot, a fresh call of an established slot, an undemanded property and a calculation
/// that fails before its store publish nothing, and a later failure of the run removes nothing.</para>
/// <para><b>Who observes.</b> A run's cache that implements this interface is told of each such
/// store, once, with the declared binding (an alias step property has no slot: its target's binding
/// is reported, as its target's entry is published on the generic strategy). The frame reads the
/// observer once, when a planned loop starts. Only a harness cache implements it
/// (<c>ZeroArgPublicationObserver</c> in the tests): no cache that <c>dotnet/src/KatLang</c> constructs does,
/// so an ordinary run pays one null check per established slot and stores nothing more. The cache's
/// own counters (<see cref="RunScopedZeroArgPropertyResultCache.PublishedCount"/>, the statistics
/// snapshot) keep counting the entries of ITS store only.</para>
/// <para><b>Observation only.</b> The call is made after the slot is stored. It evaluates nothing,
/// charges nothing and cannot change the stored value, the returned result or any later decision.</para>
/// </summary>
internal interface IPlannedLoopPublicationObserver
{
    /// <summary>
    /// A planned loop round established the slot of <paramref name="binding"/>: the round's one
    /// publication of that zero-argument property.
    /// </summary>
    void PlannedLoopSlotPublished(Property binding);
}

/// <summary>
/// The cache key, and with it the cache's semantic LAW (Lean:
/// <c>zeroArgPropertyCacheKey</c>). A stored value belongs to the declaring binding
/// in its owning invocation, or to the run when there is no owning call.
/// <list type="bullet">
///   <item>An <see cref="PropertyExposure.Exported"/> binding is self-contained:
///   the front end classifies it as independent of enclosing call inputs, and its calculation inherits
///   nothing from its reader (<c>Evaluator.EnterExportedCalculation</c>). ITS STORAGE
///   FOLLOWS ITS OWNING INVOCATION (INNER-PROPERTY LIFETIME, November 2026; until then one
///   entry per run): ONE entry per declaring scope (<see cref="StructuralOwnerIdentity"/> —
///   the same identity for every activation, open-provided wiring, or rebuilt structural
///   receiver of that scope; for an ownerless host-built declaring level, the level object by
///   reference: <see cref="PropertyDeclaringOwner"/>; an ownerless host ancestor counts by
///   reference too) and per ACTUAL CALL of the nearest enclosing owner
///   (<c>Evaluator.DeclaringInvocationIdentity</c>): every call of
///   <c>F(x) = { T = tick() ⏎ T + x }</c> evaluates its own <c>T</c>, and the accesses inside
///   one call — its rows, a callback of a <c>map</c>, a helper, an opened name, the path
///   <c>F.T</c> — share it. Where no call owns the declaring chain the environment component
///   is the shared <see cref="RunWideEnvironmentIdentity"/> sentinel and ONE entry serves the
///   run: <c>Big</c> read from two thousand calls of <c>F(x) = Big + x</c>, from each callback
///   of a <c>map</c>, from every iteration of a loop step, or inside an explicit <c>B()</c>
///   call is evaluated once.</item>
///   <item>A local-only binding (<see cref="PropertyExposure.LocalOnlyCapturedAncestorParameters"/>)
///   reads an input an enclosing owner's call binds, through the dynamically
///   threaded environments; its value is a function of the binding context, so the
///   key carries the binding-context identity at the DECLARING owner's entry (the need-cell
///   list its call boundary minted, even an empty one, or the value environment below every
///   boundary: <c>Evaluator.BindingContextIdentity</c>, CACHE-OWNER-D2) and the
///   declaring scope. Two distinct binding contexts never share an
///   entry, and consumers within one owning activation reuse its entry even through nested calls:
///   a parameterless or collecting-only owner entered by a property-style read inherits its declaring
///   activation's identity (<c>Evaluator.DeclaringBindingIdentity</c>, CACHE-OWNER-D1, COLLECT-CACHE-1),
///   so a callback, helper or
///   loop step that reads it first, a structural <c>B.V</c> and an opened <c>V</c> share one entry.
///   Scopes without an activation retain the host environment fallback.</item>
/// </list>
/// An explicit zero-supply invocation (<c>A()</c>) of the same binding computes the SAME key
/// (CACHE-PUB-1): it never reads an entry, but its owning success may establish an empty one. The
/// run identity keeps entries from crossing runs even on a host-shared cache instance. WHICH
/// completion creates the entry is <see cref="ZeroArgPropertyPublications"/>'s law (Q-37, extended
/// to invocations by CACHE-PUB-1): the outermost successful qualifying evaluation of the key.
/// HOW the property is consumed is no key component, here or in Lean: lexical and structural
/// spellings of one binding have one key (the access kind stays on
/// <see cref="ZeroArgPropertyExecution"/> for statistics only).
/// </summary>
internal readonly record struct ZeroArgPropertyCacheKey(
    object OwnerIdentity,
    object BindingIdentity,
    object ValueEnvironmentIdentity,
    object RunIdentity)
{
    /// <summary>
    /// Environment identity of the key of an exported binding that NO actual call owns (a root or
    /// module property, a member read from outside its owner's call): the run-scoped binding, one
    /// process-wide sentinel (the run identity still separates runs). An exported binding declared
    /// under a call is keyed by that call instead (<see cref="EnvironmentIdentity"/>).
    /// </summary>
    internal static object RunWideEnvironmentIdentity { get; } = new();

    /// <summary>
    /// THE ENVIRONMENT COMPONENT of a property-style key (Lean <c>propertyKeyBindingContext</c>):
    /// STORAGE FOLLOWS THE RESOLVED DECLARING BINDING AND ITS OWNING INVOCATION (INNER-PROPERTY
    /// LIFETIME, November 2026, owner decision; exposure still governs accessibility and
    /// the exported calculation's empty start, no longer how long an inner binding lives).
    /// <list type="bullet">
    ///   <item>An EXPORTED binding is keyed by the OWNING INVOCATION of its declaring chain
    ///   (<c>Evaluator.DeclaringInvocationIdentity</c>): the identity of the nearest enclosing actual
    ///   call. Every call of an owner therefore has fresh bindings for its inner properties, reads
    ///   in one call share them, and no consumer can give a binding another lifetime. When no call
    ///   owns the chain — the root, a module, a host scope, a member read from outside its owner's
    ///   call — it is the run-wide sentinel: the separate RUN-SCOPED binding, independent of every
    ///   activation of the owner. (Until this decision every exported binding was run-wide.)</item>
    ///   <item>A LOCAL-ONLY binding is keyed, as before, by the binding identity of the nearest
    ///   activated level of its declaring chain (<c>Evaluator.DeclaringBindingIdentity</c>,
    ///   CACHE-OWNER-D1) or — on a chain with no activated level (a host-built scope, a planned
    ///   loop's shadowed head) — by the binding identity at the access.</item>
    /// </list>
    /// ONE function for the property cache (<see cref="FromExecution"/>) and for a runtime-target
    /// alias's binding cell (<see cref="ForAliasBindingCell"/>), so the two lifetimes cannot drift
    /// (ALIAS-CELL-LIFETIME). An invocation identity is an object the partitioned stores hold
    /// weakly, so a call's inner entries are reclaimed with the call, like local-only ones.
    /// </summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static object EnvironmentIdentity(bool exported, ScopeCtx? declaringScope, object accessIdentity)
        => exported
            ? Evaluator.DeclaringInvocationIdentity(declaringScope) ?? RunWideEnvironmentIdentity
            : Evaluator.DeclaringBindingIdentity(declaringScope) ?? accessIdentity;

    public static ZeroArgPropertyCacheKey FromExecution(ZeroArgPropertyExecution execution)
        => new(
            execution.Owner.CacheIdentity,
            PropertyBindingIdentity.Of(execution.Binding),
            EnvironmentIdentity(
                execution.Binding.Exposure == PropertyExposure.Exported,
                execution.DeclaringScope,
                execution.ValueEnvironmentIdentity),
            execution.RunIdentity);

    /// <summary>
    /// THE KEY OF A RUNTIME-TARGET ALIAS'S BINDING CELL (ALIAS-CELL-LIFETIME, owner decision
    /// 2026-11-15: PROPERTY LIFETIME; Lean <c>aliasBindingCellKey</c>). The cell lives exactly as long
    /// as the zero-argument entry of the same row written as a property would, so its key is a
    /// property-style key: the SAME declaring-owner identity a property read uses
    /// (<see cref="PropertyDeclaringOwner.CacheIdentityOfLevel"/>: an evaluator owner's declaration and
    /// structural scope, every ownerless host level by reference, HOST-ALIAS-R14 / HOST-NESTED-1),
    /// the alias's DECLARATION in the binding slot (an inline carrier
    /// has no property and keeps its structural wiring identity; a declaration is never a
    /// property binding (<see cref="PropertyBindingIdentity"/>), so a cell key equals no
    /// property key) and the SAME environment component (<see cref="EnvironmentIdentity"/>):
    /// <list type="bullet">
    ///   <item>an alias whose own property is <see cref="PropertyExposure.Exported"/> has one cell
    ///   per OWNING INVOCATION of its declaring chain — every call of its owner establishes its own,
    ///   observations within that call share it — and ONE separate run-scoped cell for reads made
    ///   where no call owns the chain (from outside the owner, at the root);</item>
    ///   <item>a local-only alias has one cell per declaring BINDING identity: property-style reads
    ///   inherit their declaring activation's identity and share the cell, every explicit call mints
    ///   a fresh identity and gets a fresh cell (CACHE-OWNER-D1);</item>
    ///   <item>an INLINE CARRIER has no exposure, so its place decides (owner decision 2026-12-17):
    ///   one run-scoped cell per written occurrence where no actual call owns that place, and one
    ///   cell per owning call where one does;</item>
    ///   <item>a loaded module's root carrier has one run-scoped cell per module declaration across all holders;</item>
    ///   <item>a property-less transparent reference is keyed as a local-only alias.</item>
    /// </list>
    /// <paramref name="exported"/> is that decision (<c>Evaluator.AliasCellIsExported</c>).
    /// Never an activation: several activations share one binding identity.
    /// </summary>
    internal static ZeroArgPropertyCacheKey ForAliasBindingCell(
        DeclarationIdentity declaration,
        ScopeCtx? declaringScope,
        Property? binding,
        bool exported,
        object accessIdentity,
        object runIdentity)
        => new(
            binding is not null && declaringScope is { } scope
                ? PropertyDeclaringOwner.CacheIdentityOfLevel(scope)
                : StructuralOwnerIdentity.FromScope(declaringScope),
            declaration,
            EnvironmentIdentity(exported, declaringScope, accessIdentity),
            runIdentity);
}

/// <summary>
/// Declaring-scope identity of a zero-arg property owner: the owner identity
/// of every binding's key (lexical and structural access alike).
/// The evaluator rebuilds the owner
/// <see cref="Algorithm"/> record on every structural access, every lexical
/// resolution through an <c>open</c>, and every activation of a nested owner
/// (<c>ChildOf</c>/<c>AsScopeCtx</c> mint fresh records and scope contexts),
/// so keying on the owner REFERENCE would defeat reuse across those paths —
/// but erasing the owner altogether (the previous process-wide sentinel) let
/// one shared <see cref="Property"/> object placed under two different owners
/// alias to a single cache entry and return the other owner's value. The
/// value actually evaluated is the property wired to
/// <c>ScopeCtx(Owner.Parent, Owner.Opens, Owner.Properties)</c>, so this
/// identity captures that scope and its complete parent chain. Non-empty
/// opens/property-list components compare BY REFERENCE; separately allocated
/// empty components compare as resolution-equivalent because they contribute
/// nothing to lookup. Each intermediate EVALUATOR-OWNED <see cref="ScopeCtx"/> can be
/// minted afresh along a nested structural path, so comparing such a scope record
/// itself would split equivalent rebuilt paths. Rebuilt owners over the same resolving
/// scope therefore keep hitting at every nesting depth, while owners with
/// resolution-distinct components never collide.
/// <para>An OWNERLESS host-built level anywhere on the chain — the declaring level or any
/// ancestor of it — additionally contributes that level OBJECT, by reference (HOST-NESTED-1,
/// owner decision OD-1(a), October 24 2026, extending CACHE-OWNER-D3 and HOST-ALIAS-R14 from the
/// declaring level to the whole ancestry). The evaluator never copies or mints a host level, so
/// one host object reached any number of times is one identity, while two distinct host objects
/// — record-equal, sharing a property list, or a <c>with</c> copy — never are, even when empty
/// (list sharing cannot establish host identity). A host level never equals an
/// evaluator-owned level. Formerly a host ANCESTOR compared structurally, so a declaration nested
/// under two such objects shared one entry: host <c>{ S = tick(); P = { public Q = S } }</c> read as
/// <c>(S, P.Q)</c> through two of them gave <c>((1, 1), (2, 1))</c>; it is now
/// <c>((1, 1), (2, 2))</c>. This is the rule the declaring-scope relation
/// (<c>Evaluator.IsSameDeclaringScope</c>) already applied.</para>
/// <para><b>Representation (key facts per scope level, 2026-11-22; implementation-only).</b> The chain is
/// the linked <see cref="ScopeChainIdentity"/> of the first level (the owner's own components, or the scope
/// itself for <see cref="FromScope"/>), whose tail is the memoized chain identity of the parent level
/// (<see cref="ScopeKeyFacts"/>): building an identity over a memoized level costs the same at any depth, and
/// two identities over one memoized level compare in constant time. Equality and the components compared are
/// the former flat chain array's, level by level.</para>
/// </summary>
internal sealed class StructuralOwnerIdentity
{
    // The empty chain (FromScope(null)): immutable and holds nothing, so one instance serves every request.
    private static readonly StructuralOwnerIdentity EmptyChain = new(declaration: null, chain: null);

    // The chain from the first level outward; null for the empty chain. Every level of it is structure only
    // (ScopeChainIdentity): HOST-NESTED-1's ownerless host-built levels by reference, otherwise declaration identities.
    private readonly ScopeChainIdentity? _chain;
    // By reference: the owner's declaration token (FromPropertyOwner, FromPropertyScope); null otherwise.
    private readonly DeclarationIdentity? _declaration;
    private readonly int _hashCode;

    internal StructuralOwnerIdentity(DeclarationIdentity? declaration, ScopeChainIdentity? chain)
    {
        _declaration = declaration;
        _chain = chain;
        // Immutable, and hashed on every cache operation of a key (lookup, the Q-37 active-owner
        // set, publication, statistics): the chain's hash is computed once per level.
        _hashCode = HashCode.Combine(declaration is null ? 0 : RuntimeHelpers.GetHashCode(declaration), chain?.Hash ?? 0);
    }

    public static StructuralOwnerIdentity FromOwner(Algorithm owner, bool includeDeclaration = false)
        => FromOwnerComponents(
            ScopeChainIdentity.ComponentOf(owner.Declaration, owner.Opens, owner.Properties),
            owner.Parent,
            includeDeclaration ? owner.Declaration : null);

    /// <summary>
    /// A property owner's wired scope: the same construction as <see cref="FromPropertyOwner"/>,
    /// with the declaration from its owner and the resolving chain from the actual scope view.
    /// An evaluator-owned scope's identity is built once (<see cref="ScopeKeyFacts.PropertyScopeIdentity"/>);
    /// an ownerless host level has no declaration and is its own object (<see cref="FromScope"/>).
    /// </summary>
    internal static StructuralOwnerIdentity FromPropertyScope(ScopeCtx scope)
        => scope.Owner is not null
            ? ScopeKeyFacts.Of(scope).PropertyScopeIdentity()
            : FromScope(scope);

    /// <summary>
    /// The owner's own level over its parent's chain. Every cache request computes its key (CACHE-PUB-1
    /// added the explicit zero-supply invocations): over an evaluator-owned parent the chain is the
    /// parent's memoized identity and the identity last built over it is reused
    /// (<see cref="ScopeKeyFacts.ChildOwnerIdentity"/>); a host-built parent's chain is described afresh.
    /// The owner itself is an evaluator-owned level, never a host one.
    /// </summary>
    private static StructuralOwnerIdentity FromOwnerComponents(
        DeclarationIdentity? component,
        ScopeCtx? parent,
        DeclarationIdentity? declaration)
        => parent is { Owner: not null }
            ? ScopeKeyFacts.Of(parent).ChildOwnerIdentity(declaration, component)
            : new StructuralOwnerIdentity(
                declaration,
                new ScopeChainIdentity(component, hostLevel: null, ScopeKeyFacts.Describe(parent).Chain));

    internal static StructuralOwnerIdentity FromPropertyOwner(Algorithm owner)
        => FromOwner(owner, includeDeclaration: true);

    /// <summary>
    /// True when this is the property-owner identity of an owner with the declaration token
    /// <paramref name="declaration"/>, whichever lists the occurrence holds (one declaration identity is one written
    /// declaration): the root-owner check of <see cref="RootPropertyObservationSink"/>. The
    /// parent chain is deliberately not compared — wiring gives the root a run-specific parent.
    /// </summary>
    internal bool IsPropertyOwner(DeclarationIdentity? declaration)
        => declaration is not null
            && ReferenceEquals(_declaration, declaration)
            && _chain is { HostLevel: null };

    /// <summary>
    /// Whether this identity was built for exactly this owner level — the same declaration token and the same
    /// component — so it may stand for a new construction over the same parent chain
    /// (<see cref="ScopeKeyFacts.ChildOwnerIdentity"/>).
    /// </summary>
    internal bool IsOwnerIdentityOf(DeclarationIdentity? declaration, DeclarationIdentity? component)
        => ReferenceEquals(_declaration, declaration)
            && _chain is { HostLevel: null } first
            && ReferenceEquals(first.Component, component);

    /// <summary>
    /// The resolving identity of a SCOPE chain itself — each level's component, from
    /// <paramref name="scope"/> outward — with no owner declaration: what a name looked up from a
    /// body wired under <paramref name="scope"/> can select. A null scope is the empty chain.
    /// <para>Every OWNERLESS host-built level of the chain — <paramref name="scope"/> itself or any
    /// ancestor — is part of the identity as that level OBJECT, by reference: the rule
    /// <see cref="PropertyDeclaringOwner"/> applies to the properties declared there (CACHE-OWNER-D3)
    /// and the owner identity applies to its ancestors (HOST-NESTED-1). The evaluator never copies a
    /// host level, so every use through it still names one identity, while two independently
    /// constructed host levels that share a property list (or a record <c>with</c> copy) — whose
    /// property entries are already separate — share no alias memo either, whether the alias is
    /// declared in the host level itself (HOST-ALIAS-R14) or in an evaluator-owned level beneath it.
    /// Evaluator-created levels always have an owner, so rebuilt evaluator scopes keep comparing
    /// by declaration. An evaluator-owned scope's identity is built once
    /// (<see cref="ScopeKeyFacts.ScopeIdentity"/>); a host-built one is described afresh.</para>
    /// </summary>
    internal static StructuralOwnerIdentity FromScope(ScopeCtx? scope)
        => scope switch
        {
            null => EmptyChain,
            { Owner: not null } => ScopeKeyFacts.Of(scope).ScopeIdentity(),
            _ => new StructuralOwnerIdentity(declaration: null, ScopeKeyFacts.Describe(scope).Chain),
        };

    /// <summary>
    /// The same declaration token and the same resolving chain (<see cref="ScopeChainIdentity.ChainsEqual"/>):
    /// at every level the same ownerless host level (or none) and the same component, the declaration identity of a
    /// level that declares something (<see cref="ScopeChainIdentity.ComponentOf"/>). A scope level participates in
    /// name resolution ONLY through its opens and properties, so every level that declares nothing resolves alike:
    /// the parser gives every elaborated helper — for example each target of one assignment deconstruction — its own
    /// empty collections, and a per-target wrapper level must not make every target look like a different owner. A
    /// level that declares something is its declaration (THE ONE DECLARATION RULE): an occurrence that holds a list
    /// built again with the same contents is the same level, and two declarations are two levels even when they share
    /// a list.
    /// </summary>
    public override bool Equals(object? obj)
        => ReferenceEquals(this, obj)
            || (obj is StructuralOwnerIdentity other
                && _hashCode == other._hashCode
                && ReferenceEquals(_declaration, other._declaration)
                && ScopeChainIdentity.ChainsEqual(_chain, other._chain));

    public override int GetHashCode() => _hashCode;
}

/// <summary>
/// THE BINDING COMPONENT of a property-style key (<see cref="ZeroArgPropertyCacheKey.BindingIdentity"/>, the alias memo
/// <c>Evaluator.AliasTargetKey</c>; Lean: the key's <c>propertyName</c> and <c>propertyAlgorithm</c>): the property's
/// WRITTEN MEMBER, as THE ONE DECLARATION RULE compares one (<see cref="WrittenDeclarations.SameMember"/>: its name,
/// visibility, exposure, owner metadata, the declaration its value is and the scope that value is pre-wired under).
/// The component holds the record the key was
/// made from, and two records of one written member are one binding: one declaration identity is one written
/// declaration, its own declarations included, so a property list built again around record copies keys no second
/// entry. The member is compared whole, never by its name alone, because a binding is not always a declaration of the
/// level the key's owner names: a loaded module root that is an alias is wired under its chain's root level while its
/// holder is declared elsewhere, so two holders spelled alike that hold two different modules are two bindings. Any
/// other binding component (a declaration identity, an evaluator object) is no property and compares by reference.
/// </summary>
internal static class PropertyBindingIdentity
{
    /// <summary>The binding component of <paramref name="property"/>: the record itself.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static object Of(Property property) => property;

    /// <summary>Whether two binding components are one: the same object, or two records of one written member.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static bool Equal(object x, object y)
        => ReferenceEquals(x, y) || (x is Property first && y is Property second && WrittenDeclarations.SameMember(first, second));

    /// <summary>The hash of a binding component, from parts <see cref="Equal"/> compares.</summary>
    internal static int Hash(object binding)
        => binding is Property property
            ? HashCode.Combine(
                property.Name is { } name ? StringComparer.Ordinal.GetHashCode(name) : 0,
                property.IsPublic,
                property.Exposure,
                property.Value switch
                {
                    Algorithm.Builtin builtin => builtin.Id.GetHashCode(),
                    { Declaration: { } declaration } => RuntimeHelpers.GetHashCode(declaration),
                    var value => RuntimeHelpers.GetHashCode(value),
                })
            : RuntimeHelpers.GetHashCode(binding);
}

internal sealed class ZeroArgPropertyCacheKeyComparer : IEqualityComparer<ZeroArgPropertyCacheKey>
{
    public static ZeroArgPropertyCacheKeyComparer Instance { get; } = new();

    private ZeroArgPropertyCacheKeyComparer()
    {
    }

    // The reference components first: they decide most mismatches without reading the owner's chain.
    public bool Equals(ZeroArgPropertyCacheKey x, ZeroArgPropertyCacheKey y)
        => PropertyBindingIdentity.Equal(x.BindingIdentity, y.BindingIdentity)
            && ReferenceEquals(x.ValueEnvironmentIdentity, y.ValueEnvironmentIdentity)
            && ReferenceEquals(x.RunIdentity, y.RunIdentity)
            && OwnerIdentityEquals(x.OwnerIdentity, y.OwnerIdentity);

    /// <summary>
    /// Declaring-scope identity is a computed <see cref="StructuralOwnerIdentity"/>
    /// whose equality treats levels that declare nothing as resolution-equivalent and
    /// compares every other evaluator-owned level by its declaration identity (THE ONE DECLARATION RULE) — or, for a property declared in an
    /// ownerless host-built level (<see cref="PropertyDeclaringOwner"/>, CACHE-OWNER-D3), that
    /// <see cref="ScopeCtx"/> object itself, compared by REFERENCE (never its record equality).
    /// The two kinds never collide: a structural identity equals only a structural identity.
    /// </summary>
    internal static bool OwnerIdentityEquals(object x, object y)
        => ReferenceEquals(x, y)
            || (x is StructuralOwnerIdentity structural && structural.Equals(y));

    public int GetHashCode(ZeroArgPropertyCacheKey obj)
    {
        var hash = new HashCode();
        hash.Add(obj.OwnerIdentity is StructuralOwnerIdentity structural
            ? structural.GetHashCode()
            : RuntimeHelpers.GetHashCode(obj.OwnerIdentity));
        hash.Add(PropertyBindingIdentity.Hash(obj.BindingIdentity));
        hash.Add(RuntimeHelpers.GetHashCode(obj.ValueEnvironmentIdentity));
        hash.Add(RuntimeHelpers.GetHashCode(obj.RunIdentity));
        return hash.ToHashCode();
    }
}

/// <summary>
/// THE PUBLICATION LAW of the zero-argument property cache (Q-37, owner decision October 11
/// 2026, superseding the first-successful-completion rule; extended to qualifying explicit
/// zero-supply invocations by CACHE-PUB-1, owner decision October 22 2026; Lean
/// <c>evalZeroArgPropertyAccessCounted</c> over <c>EvalState.activeZeroArgProperties</c> with a
/// <c>read</c> or <c>invoke</c> request): the OUTERMOST successful qualifying evaluation of a key
/// owns its entry — a property-style read (<see cref="EvaluateMiss"/> after a miss) or an explicit
/// zero-supply invocation (<see cref="Invoke"/>) alike, in ONE ownership domain (one active set).
/// An invocation never obtains its result from an established entry and never replaces it.
/// <list type="bullet">
///   <item>A miss on a key no evaluation is currently executing makes that access the key's
///   OWNER: the key is ACTIVE while the owner's body runs and stops being active on every exit
///   (success, ordinary failure, resource limit, host exception, cancellation).</item>
///   <item>A miss on an ACTIVE key is RE-ENTRANT — the same binding reached again, directly
///   (<c>A → A</c>) or indirectly (<c>A → B → A</c>), before its owner finished: it evaluates
///   the body and returns its own (possibly intermediate) result, but publishes NOTHING. It
///   never waits on the owner, so there is no self-await and no deadlock.</item>
///   <item>Only the owner's SUCCESS is published, so every later property-style read reuses the
///   owner's result. A failed owner publishes nothing for its key; entries that OTHER keys'
///   owners published meanwhile stay (there is no rollback).</item>
///   <item>Publication never replaces an entry (under the law no other completion can reach an
///   active key's entry; <see cref="PartitionedMap{TKey, TValue}.TryAdd"/> keeps that guarantee
///   unconditional).</item>
/// </list>
/// Within one run evaluation is serial — the async twin awaits every access before
/// continuing — so the active set is exactly the owners on the current evaluation chain.
/// The set is keyed by the full cache key, run identity included, so a nested run sharing a
/// cache instance never sees another run's owners. Ordinary hits pay nothing extra; a miss
/// adds one set insertion and removal around the body. Not thread-safe, like the caches
/// that use it (run-scoped, sequential access).
/// <para><b>Passive observation (IV-1).</b> An optional run-owned
/// <see cref="RootPropertyObservationSink"/> is told about each publication right after this
/// law has made it, in publication order, and about nothing else: never a hit, a re-entrant
/// completion, or a failure. The sink only records; it cannot change the decision, the stored
/// entry, or the returned result. Without a sink the cost is one null check per publication.</para>
/// <para><b>Storage.</b> The published entries of LOCAL-ONLY keys are partitioned by their
/// binding-context identity (<see cref="PartitionedMap{TKey, TValue}"/>), so they are stored as long as
/// that identity is reachable; exported entries are stored for the run. No key can reach an entry
/// after its identity is gone, so this decides no hit, miss or publication. The partition table is the
/// PROMPT-RECLAIM form (<see cref="BindingContextPartitionTable"/>, property-cache prompt reclaim,
/// 2026-11-17): a dead identity's entry is freed in place when the table fills, instead of waiting for
/// finalizers, so a loop that mints one identity per step keeps a flat peak. That form is sequential,
/// and so is every access here: the run's one evaluation flow (above) performs each table operation to
/// completion — none awaits or calls back into evaluation, and <c>evaluate</c> runs only between them.</para>
/// </summary>
internal sealed class ZeroArgPropertyPublications(
    RootPropertyObservationSink? sink = null,
    BindingContextPartitionTable? partitions = null,
    int partitionStore = 0)
{
    // Published entries, partitioned by binding-context identity: a local-only entry is stored while
    // its identity is reachable, an exported one for the run (PartitionedMap: storage only, never a
    // change of which entry a key finds), in a prompt-reclaim table. A cache with further
    // identity-partitioned stores passes the table they share and this store's slot in it.
    private readonly PartitionedMap<ZeroArgPropertyCacheKey, ZeroArgPropertyResult> _published = partitions is null
        ? new(ZeroArgPropertyCacheKeyComparer.Instance, BindingContextPartitions.OfPropertyKey)
        : new(ZeroArgPropertyCacheKeyComparer.Instance, BindingContextPartitions.OfPropertyKey, partitions, partitionStore);
    // Transient: only the owners on the current evaluation chain, so it stays a plain set.
    private readonly HashSet<ZeroArgPropertyCacheKey> _active = new(ZeroArgPropertyCacheKeyComparer.Instance);

    /// <summary>
    /// Number of entries published in this run. Monotonic: nothing published is ever removed, so this
    /// is the count an unpartitioned store would hold.
    /// </summary>
    internal int Count => BindingContextPartitions.SaturatedCount(_published.AddedCount);

    /// <summary>TEST SEAM: live binding-context partitions of the published entries.</summary>
    internal int LivePartitionCount() => _published.LivePartitionCount();

    /// <summary>TEST SEAM: the entry capacity of the published entries' prompt-reclaim partition table.</summary>
    internal int PromptTableCapacity => _published.PromptTableCapacity;

    /// <summary>Number of keys whose owner is still evaluating (zero between accesses).</summary>
    internal int ActiveOwnerCount => _active.Count;

    internal bool TryGetPublished(ZeroArgPropertyCacheKey key, out ZeroArgPropertyResult result)
        => _published.TryGetValue(key, out result);

    /// <summary>
    /// Whether a property-style read of <paramref name="key"/> issued NOW obtains the value this law
    /// publishes for the key: a published entry is served as is, and a miss on a key no evaluation is
    /// running makes the read the key's OWNER, whose success is exactly the entry it publishes (no other
    /// completion can publish an active key). Only a read of an ACTIVE key is re-entrant and returns an
    /// intermediate value that is never published. Non-evaluating and charge-free; see
    /// <see cref="IZeroArgPropertyResultCache.ReadObtainsPublishedValue"/>.
    /// </summary>
    internal bool ReadObtainsPublishedValue(ZeroArgPropertyCacheKey key)
        => _published.ContainsKey(key) || !_active.Contains(key);

    /// <summary>
    /// Evaluates a MISS of <paramref name="key"/> under the publication law;
    /// <paramref name="published"/> reports whether this access published its result.
    /// </summary>
    internal EvalResult<ZeroArgPropertyResult> EvaluateMiss(
        ZeroArgPropertyCacheKey key,
        Func<EvalResult<ZeroArgPropertyResult>> evaluate,
        out bool published)
    {
        published = false;
        if (!_active.Add(key))
            return evaluate();

        EvalResult<ZeroArgPropertyResult> result;
        try
        {
            result = evaluate();
        }
        finally
        {
            _active.Remove(key);
        }

        if (!result.IsError && _published.TryAdd(key, result.Value))
        {
            published = true;
            sink?.Published(key, result.Value);
        }

        return result;
    }

    /// <summary>
    /// A qualifying explicit zero-supply INVOCATION of <paramref name="key"/> (CACHE-PUB-1; Lean: the
    /// <c>invoke</c> request of <c>evalZeroArgPropertyAccessCounted</c>). <paramref name="evaluate"/>
    /// ALWAYS runs: an established entry never satisfies an invocation, and it is left unchanged
    /// (the invocation neither marks the key nor publishes). On an EMPTY entry the invocation is a
    /// request of the very law <see cref="EvaluateMiss"/> implements — the key's owner when no
    /// evaluation of it is running, re-entrant otherwise — so its owning success establishes the
    /// entry (and is observed exactly like a read's publication).
    /// </summary>
    internal EvalResult<ZeroArgPropertyResult> Invoke(
        ZeroArgPropertyCacheKey key,
        Func<EvalResult<ZeroArgPropertyResult>> evaluate,
        out bool published)
    {
        if (_published.ContainsKey(key))
        {
            published = false;
            return evaluate();
        }

        return EvaluateMiss(key, evaluate, out published);
    }

    /// <summary>MIRROR OF <see cref="Invoke"/> — keep in lock-step.</summary>
    internal ValueTask<EvalResult<ZeroArgPropertyResult>> InvokeAsync(
        ZeroArgPropertyCacheKey key,
        Func<ValueTask<EvalResult<ZeroArgPropertyResult>>> evaluateAsync)
        => _published.ContainsKey(key) ? evaluateAsync() : EvaluateMissAsync(key, evaluateAsync);

    /// <summary>MIRROR OF <see cref="EvaluateMiss"/> — keep in lock-step.</summary>
    internal async ValueTask<EvalResult<ZeroArgPropertyResult>> EvaluateMissAsync(
        ZeroArgPropertyCacheKey key,
        Func<ValueTask<EvalResult<ZeroArgPropertyResult>>> evaluateAsync)
    {
        if (!_active.Add(key))
            return await evaluateAsync().ConfigureAwait(FoldTrampoline.CaptureFoldContext);

        EvalResult<ZeroArgPropertyResult> result;
        try
        {
            result = await evaluateAsync().ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        }
        finally
        {
            _active.Remove(key);
        }

        if (!result.IsError && _published.TryAdd(key, result.Value))
            sink?.Published(key, result.Value);
        return result;
    }
}

internal sealed class UncachedZeroArgPropertyResultCache : IZeroArgPropertyResultCache
{
    // Statistics only, partitioned by binding-context identity like the stores of the run-scoped cache, in
    // a prompt-reclaim table (deconstruction-memo prompt reclaim, 2026-11-18), which is sequential. So is
    // every access: a statistics cache is made for a run (CreateForRun) and evaluated only synchronously —
    // it is no IAsyncZeroArgPropertyResultCache, so the async twin never takes it —, and GetOrEvaluate adds
    // the key before `evaluate` runs, never during it.
    private readonly PartitionedSet<ZeroArgPropertyCacheKey>? _seenKeys;
    private readonly ZeroArgPropertyResultCacheStatsCollector? _stats;
    private int _repeatedMissRequests;

    /// <summary>
    /// Shared STATELESS pass-through instance. It records no bookkeeping at all:
    /// this singleton is process-wide, thread safety in evaluation is by
    /// per-run isolation (see <see cref="EvaluationBudget"/>), and the seen-key
    /// tracking holds strong references to the run's algorithms, bindings, and
    /// environments — a shared mutable set was both a concurrency corruption
    /// source and an unbounded process-lifetime retention of every evaluated
    /// AST. Use <see cref="CreateForRun"/> when snapshot statistics are wanted.
    /// </summary>
    public static UncachedZeroArgPropertyResultCache Instance { get; } = new(trackStatistics: false);

    internal static UncachedZeroArgPropertyResultCache CreateForRun()
        => new(trackStatistics: true);

    private UncachedZeroArgPropertyResultCache(bool trackStatistics)
    {
        if (trackStatistics)
        {
            _seenKeys = new(ZeroArgPropertyCacheKeyComparer.Instance, BindingContextPartitions.OfPropertyKey);
            _stats = new();
        }
    }

    public EvalResult<ZeroArgPropertyResult> GetOrEvaluate(
        ZeroArgPropertyExecution execution,
        Func<EvalResult<ZeroArgPropertyResult>> evaluate)
    {
        if (_stats is null || _seenKeys is null)
            return evaluate();

        var key = ZeroArgPropertyCacheKey.FromExecution(execution);
        _stats.RecordRequest(execution.AccessKind);
        _stats.RecordMiss(execution.AccessKind);

        if (!_seenKeys.Add(key))
            _repeatedMissRequests++;

        return evaluate();
    }

    /// <summary>A cache that stores nothing publishes nothing: an invocation simply executes.</summary>
    public EvalResult<ZeroArgPropertyResult> Invoke(
        ZeroArgPropertyExecution execution,
        Func<EvalResult<ZeroArgPropertyResult>> evaluate)
        => evaluate();

    /// <summary>The twins' view (<see cref="IZeroArgPropertyResultCache.TwinView"/>): the same statistics, nothing stored.</summary>
    public IAsyncZeroArgPropertyResultCache? TwinView => _twinView ??= new TwinPropertyView(this);

    private TwinPropertyView? _twinView;

    // The requests a twin makes are recorded exactly as GetOrEvaluate records them, before the evaluation.
    private void RecordTwinRequest(ZeroArgPropertyExecution execution)
    {
        if (_stats is null || _seenKeys is null)
            return;

        var key = ZeroArgPropertyCacheKey.FromExecution(execution);
        _stats.RecordRequest(execution.AccessKind);
        _stats.RecordMiss(execution.AccessKind);
        if (!_seenKeys.Add(key))
            _repeatedMissRequests++;
    }

    private sealed class TwinPropertyView(UncachedZeroArgPropertyResultCache cache) : IAsyncZeroArgPropertyResultCache
    {
        public EvalResult<ZeroArgPropertyResult> GetOrEvaluate(ZeroArgPropertyExecution execution, Func<EvalResult<ZeroArgPropertyResult>> evaluate)
            => cache.GetOrEvaluate(execution, evaluate);

        public EvalResult<ZeroArgPropertyResult> Invoke(ZeroArgPropertyExecution execution, Func<EvalResult<ZeroArgPropertyResult>> evaluate)
            => cache.Invoke(execution, evaluate);

        public ValueTask<EvalResult<ZeroArgPropertyResult>> GetOrEvaluateAsync(
            ZeroArgPropertyExecution execution, Func<ValueTask<EvalResult<ZeroArgPropertyResult>>> evaluateAsync)
        {
            cache.RecordTwinRequest(execution);
            return evaluateAsync();
        }

        public ValueTask<EvalResult<ZeroArgPropertyResult>> InvokeAsync(
            ZeroArgPropertyExecution execution, Func<ValueTask<EvalResult<ZeroArgPropertyResult>>> evaluateAsync)
            => evaluateAsync();
    }

    public ZeroArgPropertyResultCacheSnapshot GetSnapshot()
        => (_stats ?? new ZeroArgPropertyResultCacheStatsCollector()).CreateSnapshot(
            distinctKeysCreated: _seenKeys is null ? 0 : BindingContextPartitions.SaturatedCount(_seenKeys.AddedCount),
            repeatedMissRequests: _repeatedMissRequests,
            maxCacheSize: 0);

    /// <summary>TEST SEAM: live binding-context partitions of the seen-key statistics (zero without statistics).</summary>
    internal int LivePartitionCount() => _seenKeys?.LivePartitionCount() ?? 0;

    /// <summary>TEST SEAM: the entry capacity of the seen-key statistics' prompt-reclaim partition table (zero without statistics).</summary>
    internal int PromptTableCapacity => _seenKeys?.PromptTableCapacity ?? 0;
}

/// <summary>
/// The synchronous run-scoped zero-argument property cache: the published entries of the run under
/// the one publication law (<see cref="ZeroArgPropertyPublications"/>) and, optionally, snapshot
/// STATISTICS (<see cref="GetSnapshot"/>) for tests and diagnostics harnesses.
/// <para><b>Statistics are opt-out (implementation-only, unobservable).</b> Nothing a run computes
/// reads them: the evaluator, the engine and the public results never consult a snapshot. They cost
/// every read a second key probe (the seen-key set, whose equality walks the owner identity's scope
/// chain once the key has been seen), every miss a third and every store a fourth, and their two key
/// sets hold keys for as long as the published store does. Every cache that <c>dotnet/src/KatLang</c>
/// constructs — the public evaluator entries, the engine, the internal harness entries and the
/// cache-pairing factory — therefore passes <c>collectStatistics: false</c>; a cache a test or
/// harness constructs to read statistics keeps the default. The flag decides only that
/// bookkeeping: with or without it the cache computes the same keys, serves the same hits, runs the
/// same misses, publishes the same entries and returns the same results, so no value, charge,
/// diagnostic or limit verdict depends on it.</para>
/// </summary>
internal sealed class RunScopedZeroArgPropertyResultCache : IZeroArgPropertyResultCache
{
    // With statistics, the published entries and the two statistics key sets are partitioned by
    // binding-context identity in ONE shared prompt-reclaim table, one weak entry per identity (slots:
    // published, seen, missed). A local-only key leaves the statistics sets only when no key can name its
    // identity again, so the distinct-key count (the seen set's monotonic AddedCount) and the repeated-miss
    // count are unchanged. Without statistics the published entries keep a one-slot table of their own.
    private const int PublishedStore = 0;
    private const int SeenKeysStore = 1;
    private const int MissedKeysStore = 2;
    private const int PartitionStoreCount = 3;

    private readonly ZeroArgPropertyPublications _results;
    // Null when the cache was constructed without statistics.
    private readonly Statistics? _statistics;

    /// <param name="observationSink">The engine run's optional passive root-property observer.</param>
    /// <param name="collectStatistics">
    /// Whether to keep the snapshot statistics (<see cref="GetSnapshot"/>). The default keeps them for
    /// the tests and harnesses that read them; production construction sites pass <c>false</c>.
    /// </param>
    public RunScopedZeroArgPropertyResultCache(
        RootPropertyObservationSink? observationSink = null,
        bool collectStatistics = true)
    {
        if (!collectStatistics)
        {
            _results = new ZeroArgPropertyPublications(observationSink);
            return;
        }

        var partitions = new BindingContextPartitionTable(PartitionStoreCount);
        _results = new ZeroArgPropertyPublications(observationSink, partitions, PublishedStore);
        _statistics = new Statistics(partitions);
    }

    /// <summary>Whether this cache keeps snapshot statistics (<see cref="GetSnapshot"/>).</summary>
    internal bool CollectsStatistics => _statistics is not null;

    public EvalResult<ZeroArgPropertyResult> GetOrEvaluate(
        ZeroArgPropertyExecution execution,
        Func<EvalResult<ZeroArgPropertyResult>> evaluate)
    {
        var key = ZeroArgPropertyCacheKey.FromExecution(execution);
        var statistics = _statistics;
        statistics?.RecordRequest(execution.AccessKind, key);

        if (_results.TryGetPublished(key, out var cached))
        {
            statistics?.RecordHit(execution.AccessKind);
            return EvalResult<ZeroArgPropertyResult>.Ok(cached);
        }

        statistics?.RecordMiss(execution.AccessKind, key);

        // A re-entrant miss (an outer evaluation of this key is still running) evaluates
        // but never publishes; the outermost successful evaluation publishes (Q-37).
        var result = _results.EvaluateMiss(key, evaluate, out var published);
        if (result.IsError)
            return result.Error;

        if (published)
            statistics?.RecordStore(execution.AccessKind, key, _results.Count);

        return result;
    }

    /// <summary>
    /// A qualifying explicit zero-supply invocation (CACHE-PUB-1): never a request of the read
    /// statistics (it is no property-style access and can never hit); an owning publication is
    /// counted as a store of the <see cref="ZeroArgPropertyAccessKind.Invocation"/> kind.
    /// </summary>
    public EvalResult<ZeroArgPropertyResult> Invoke(
        ZeroArgPropertyExecution execution,
        Func<EvalResult<ZeroArgPropertyResult>> evaluate)
    {
        var key = ZeroArgPropertyCacheKey.FromExecution(execution);
        var result = _results.Invoke(key, evaluate, out var published);
        if (published)
            _statistics?.RecordStore(ZeroArgPropertyAccessKind.Invocation, key, _results.Count);

        return result;
    }

    /// <summary>Keys whose owning evaluation is still running (zero between accesses).</summary>
    internal int ActiveOwnerCount => _results.ActiveOwnerCount;

    public bool ReadObtainsPublishedValue(ZeroArgPropertyCacheKey key) => _results.ReadObtainsPublishedValue(key);

    /// <summary>
    /// The twins' view (<see cref="IZeroArgPropertyResultCache.TwinView"/>): this cache's store, publication
    /// law and statistics through the asynchronous members.
    /// </summary>
    public IAsyncZeroArgPropertyResultCache? TwinView => _twinView ??= new TwinPropertyView(this);

    private TwinPropertyView? _twinView;

    /// <summary>
    /// The twins' counterpart of <see cref="GetOrEvaluate"/> (their view's member): the same request, hit, miss
    /// and store statistics around the asynchronous member of the same publication law. Keep the two in
    /// lock-step by hand: the asynchronous law reports no publication flag, so a store is recognized after the
    /// evaluation, which is why no twin marker pairs them.
    /// </summary>
    private async ValueTask<EvalResult<ZeroArgPropertyResult>> GetOrEvaluateAsync(
        ZeroArgPropertyExecution execution,
        Func<ValueTask<EvalResult<ZeroArgPropertyResult>>> evaluate)
    {
        var key = ZeroArgPropertyCacheKey.FromExecution(execution);
        var statistics = _statistics;
        statistics?.RecordRequest(execution.AccessKind, key);

        if (_results.TryGetPublished(key, out var cached))
        {
            statistics?.RecordHit(execution.AccessKind);
            return EvalResult<ZeroArgPropertyResult>.Ok(cached);
        }

        statistics?.RecordMiss(execution.AccessKind, key);

        // A re-entrant miss (an outer evaluation of this key is still running) evaluates
        // but never publishes; the outermost successful evaluation publishes (Q-37).
        var result = await _results.EvaluateMissAsync(key, evaluate).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        if (result.IsError)
            return result.Error;

        // The key was unpublished before this miss, and only its owner can publish it: published now means
        // published by this access.
        if (_results.TryGetPublished(key, out _))
            statistics?.RecordStore(execution.AccessKind, key, _results.Count);

        return result;
    }

    /// <summary>The twins' counterpart of <see cref="Invoke"/> (their view's member), as for <see cref="GetOrEvaluateAsync"/>.</summary>
    private async ValueTask<EvalResult<ZeroArgPropertyResult>> InvokeAsync(
        ZeroArgPropertyExecution execution,
        Func<ValueTask<EvalResult<ZeroArgPropertyResult>>> evaluate)
    {
        var key = ZeroArgPropertyCacheKey.FromExecution(execution);
        var established = _results.TryGetPublished(key, out _);
        var result = await _results.InvokeAsync(key, evaluate).ConfigureAwait(FoldTrampoline.CaptureFoldContext);
        // An empty entry the invocation owned and established (as for a read, only its owner publishes it).
        if (!established && !result.IsError && _results.TryGetPublished(key, out _))
            _statistics?.RecordStore(ZeroArgPropertyAccessKind.Invocation, key, _results.Count);

        return result;
    }

    private sealed class TwinPropertyView(RunScopedZeroArgPropertyResultCache cache) : IAsyncZeroArgPropertyResultCache
    {
        public EvalResult<ZeroArgPropertyResult> GetOrEvaluate(ZeroArgPropertyExecution execution, Func<EvalResult<ZeroArgPropertyResult>> evaluate)
            => cache.GetOrEvaluate(execution, evaluate);

        public EvalResult<ZeroArgPropertyResult> Invoke(ZeroArgPropertyExecution execution, Func<EvalResult<ZeroArgPropertyResult>> evaluate)
            => cache.Invoke(execution, evaluate);

        public bool ReadObtainsPublishedValue(ZeroArgPropertyCacheKey key) => cache.ReadObtainsPublishedValue(key);

        public ValueTask<EvalResult<ZeroArgPropertyResult>> GetOrEvaluateAsync(
            ZeroArgPropertyExecution execution, Func<ValueTask<EvalResult<ZeroArgPropertyResult>>> evaluateAsync)
            => cache.GetOrEvaluateAsync(execution, evaluateAsync);

        public ValueTask<EvalResult<ZeroArgPropertyResult>> InvokeAsync(
            ZeroArgPropertyExecution execution, Func<ValueTask<EvalResult<ZeroArgPropertyResult>>> evaluateAsync)
            => cache.InvokeAsync(execution, evaluateAsync);
    }

    /// <summary>Number of entries published in this run (monotonic).</summary>
    internal int PublishedCount => _results.Count;

    /// <summary>
    /// TEST SEAM: the live binding-context partitions of each identity-partitioned store (published
    /// entries, seen keys, keys missed without a store). The two statistics stores count zero when the
    /// cache keeps no statistics.
    /// </summary>
    internal (int Published, int SeenKeys, int MissedWithoutStore) LivePartitionCounts()
        => (_results.LivePartitionCount(),
            _statistics?.SeenKeys.LivePartitionCount() ?? 0,
            _statistics?.MissedKeysWithoutStore.LivePartitionCount() ?? 0);

    /// <summary>TEST SEAM: the entry capacity of the prompt-reclaim partition table (shared by all stores with statistics).</summary>
    internal int PromptTableCapacity => _results.PromptTableCapacity;

    /// <summary>
    /// The run's statistics so far.
    /// </summary>
    /// <exception cref="InvalidOperationException">The cache was constructed without statistics.</exception>
    public ZeroArgPropertyResultCacheSnapshot GetSnapshot()
        => (_statistics ?? throw new InvalidOperationException(
                "This zero-argument property cache was constructed without statistics (collectStatistics: false)."))
            .CreateSnapshot();

    /// <summary>The snapshot statistics of one cache: request, hit, miss and store counters and their key sets.</summary>
    private sealed class Statistics(BindingContextPartitionTable partitions)
    {
        private readonly ZeroArgPropertyResultCacheStatsCollector _counters = new();
        private int _repeatedMissRequests;
        private int _maxCacheSize;

        internal PartitionedSet<ZeroArgPropertyCacheKey> SeenKeys { get; } = new(
            ZeroArgPropertyCacheKeyComparer.Instance, BindingContextPartitions.OfPropertyKey, partitions, SeenKeysStore);

        internal PartitionedSet<ZeroArgPropertyCacheKey> MissedKeysWithoutStore { get; } = new(
            ZeroArgPropertyCacheKeyComparer.Instance, BindingContextPartitions.OfPropertyKey, partitions, MissedKeysStore);

        internal void RecordRequest(ZeroArgPropertyAccessKind accessKind, ZeroArgPropertyCacheKey key)
        {
            _counters.RecordRequest(accessKind);
            SeenKeys.Add(key);
        }

        internal void RecordHit(ZeroArgPropertyAccessKind accessKind) => _counters.RecordHit(accessKind);

        internal void RecordMiss(ZeroArgPropertyAccessKind accessKind, ZeroArgPropertyCacheKey key)
        {
            _counters.RecordMiss(accessKind);
            if (!MissedKeysWithoutStore.Add(key))
                _repeatedMissRequests++;
        }

        internal void RecordStore(ZeroArgPropertyAccessKind accessKind, ZeroArgPropertyCacheKey key, int publishedCount)
        {
            _counters.RecordStore(accessKind);
            MissedKeysWithoutStore.Remove(key);
            if (publishedCount > _maxCacheSize)
                _maxCacheSize = publishedCount;
        }

        internal ZeroArgPropertyResultCacheSnapshot CreateSnapshot()
            => _counters.CreateSnapshot(
                distinctKeysCreated: BindingContextPartitions.SaturatedCount(SeenKeys.AddedCount),
                repeatedMissRequests: _repeatedMissRequests,
                maxCacheSize: _maxCacheSize);
    }
}
