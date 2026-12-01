"""Q1 probe instrumentation: reads the pristine tracked sources of the repository and writes patched copies
into this scratch tree. Usage: python instrument.py <repository>. Re-runnable (always starts from the repository text)."""
from pathlib import Path
import sys

repo = Path(sys.argv[1])
here = Path(__file__).parent


class Patch:
    def __init__(self, name):
        self.name = name
        self.text = (repo / 'dotnet/src/KatLang' / name).read_text(encoding='utf-8-sig')

    def replace(self, before, after):
        assert self.text.count(before) == 1, (self.name, self.text.count(before), before)
        self.text = self.text.replace(before, after)

    def before(self, anchor, inserted):
        self.replace(anchor, inserted + anchor)

    def after(self, anchor, inserted):
        self.replace(anchor, anchor + inserted)

    def write(self):
        (here / 'dotnet/src/KatLang' / self.name).write_text(self.text, encoding='utf-8')


g = Patch('PropertyDependencyGraph.cs')
g.replace('internal static class PropertyDependencyGraphBuilder', 'internal static partial class PropertyDependencyGraphBuilder')

# Window observation on the memo.
g.replace('        private long _providerWindowTaints;',
          '        internal bool Q1Window => _providerWindow is not null;\n'
          '        internal long Q1Taints => _providerWindowTaints;\n'
          '        internal int Q1Opens;\n'
          '        internal string? Q1LastPath;\n'
          '        private long _providerWindowTaints;')
g.before('            _providerWindow = (provider.Sealed ?? CompletingUnit!, provider.Scope);', '            Q1Opens++;\n')

# The probe hook: after the existing empty shortcut, before the ordinary output request.
g.before('        return algorithm is Algorithm.User { IsAssignmentDeconstructionSource: true } source',
         '        if (Q1Intercept(algorithm, memos) is { } q1Redirected) return q1Redirected;\n\n')
g.after('        if (memos.SharedMemo.HasEmptyCompletedModuleOutput(algorithm))\n        {',
        '\n            Q1EmptyShortcuts++;')
# The forced ordinary walk (limits experiment): the shipped empty shortcut is not taken, in the shared modes too.
g.replace('        if (memos.SharedMemo.HasEmptyCompletedModuleOutput(algorithm))',
          '        if (Q1Mode != Q1Route.ForcedWalk && memos.SharedMemo.HasEmptyCompletedModuleOutput(algorithm))')

# Walk traces: every context a walk enters, every local-member selection.
g.before('            if (body is not null) NoteProviderWindowBody(at, body);',
         '            if (Q1Trace is not null && body is not null) Q1TraceContext(at, body);\n')
g.after('            internal override CompletedStaticStructures.BodyFacts? Facts(StaticScopeKey key)\n            {',
        '\n                Q1ReadFacts(source, key);')
g.replace('        internal bool SelectsLocalMember(SummaryReference reference, CompletedStructureContext level)\n        {',
          '        internal bool SelectsLocalMember(SummaryReference reference, CompletedStructureContext level)\n'
          '        {\n'
          '            var q1Selected = Q1SelectsLocalMember(reference, level);\n'
          '            if (Q1Trace is not null) Q1TraceLocal(reference, level, q1Selected);\n'
          '            return q1Selected;\n'
          '        }\n\n'
          '        private bool Q1SelectsLocalMember(SummaryReference reference, CompletedStructureContext level)\n        {')
g.before('            if (_providerWindow is not null) _providerWindowTaints++;\n            _regionNames ??= new(new NameSetInterner());',
         '            Q1Trace?.Add("shared-region");\n')

# Return paths of GetAlgorithmSummary.
g.replace('        if (canShare && independent.TryGetValue(algorithm, out var shared)) return shared;',
          '        if (canShare && independent.TryGetValue(algorithm, out var shared)) { Q1Path(memos, algorithm, exactContext, context, "independent-hit", shared); return shared; }')
g.replace('            memos.SharedMemo.UseContext();\n            memos.SharedMemo.NoteProviderWindowReuse(result);\n            return result;',
          '            memos.SharedMemo.UseContext();\n            memos.SharedMemo.NoteProviderWindowReuse(result);\n'
          '            Q1Path(memos, algorithm, exactContext, context, "contextual-hit", result);\n            return result;')
g.replace('            memos.SharedMemo.NoteKeptProviderResult(adopted);\n            return adopted;',
          '            memos.SharedMemo.NoteKeptProviderResult(adopted);\n'
          '            Q1Path(memos, algorithm, exactContext, context, "adopted", adopted);\n            return adopted;')
g.replace('            memos.SharedMemo.NoteProviderWindowResult(result);\n            return result;',
          '            memos.SharedMemo.NoteProviderWindowResult(result);\n'
          '            Q1Path(memos, algorithm, exactContext, context, "computed", result);\n            return result;')
g.replace('            memos.Observations?.RecordCompletedProviderSummaryKept();\n        }\n\n        return result;',
          '            memos.Observations?.RecordCompletedProviderSummaryKept();\n            Q1Staged = true;\n        }\n'
          '        Q1Path(memos, algorithm, exactContext, context, Q1Staged ? "window-kept" : keeps ? "window-unstorable" : "window-refused", result);\n'
          '        Q1Staged = false;\n\n        return result;')

# View-specific memo experiment (December 1, 2026; ViewProbe.cs). Every contextual read and write of the summary memo
# goes through one probe call, which answers it as production does (Q1MemoMode.Production), from entries kept apart by
# the view that computed them (Apart), or from production's entry with its owners bound by the requested view (Bind).
# The window bookkeeping still sees the stored object, so what a window counts as reuse is production's.
g.replace('        if (cache.TryGetValue(key, out var result))\n        {\n            memos.SharedMemo.UseContext();\n'
          '            memos.SharedMemo.NoteProviderWindowReuse(result);\n',
          '        if (Q1ContextualHit(memos, cache, key, algorithm, context, out var result, out var q1Stored))\n        {\n'
          '            memos.SharedMemo.UseContext();\n            memos.SharedMemo.NoteProviderWindowReuse(q1Stored);\n')
g.replace('                cache[key] = adopted;', '                Q1ContextualStore(memos.SharedMemo, cache, key, algorithm, adopted);')
g.replace('            if (uses == memos.SharedMemo.ContextUses) independent.Add(algorithm, result);\n            else cache[key] = result;',
          '            if (uses == memos.SharedMemo.ContextUses) independent.Add(algorithm, result);\n'
          '            else Q1ContextualStore(memos.SharedMemo, cache, key, algorithm, result);')
g.replace('        if (isIndependent) independent.Add(algorithm, result);\n        else cache[key] = result;',
          '        if (isIndependent) independent.Add(algorithm, result);\n'
          '        else Q1ContextualStore(memos.SharedMemo, cache, key, algorithm, result);')
assert 'cache[key] =' not in g.text, 'a contextual store the view experiment does not route'
g.before('        internal readonly BranchContextInterner BranchContexts = new();',
         '        // The body each contextual entry was computed for (Bind, the census), and the entries kept apart by that body (Apart).\n'
         '        internal Dictionary<(StaticLookupFacts Facts, StaticScopeKey Key), Algorithm>? Q1ComputedFor;\n'
         '        internal Dictionary<Q1ViewKey, AlgorithmSummary>? Q1ByView;\n'
         '        internal bool Q1OrdinaryOracle;\n\n')
# A copy of a completed seed with every owner it names (bound owners, qualifying owners) replaced: the absorbed parts,
# their order and sharing, and the deferred-member marks are those of the original (Reanchored's walk).
g.before('        internal void MarkDeferredMember() => _deferredMember = true;',
         '        internal SummarySeed Q1Rebound(Func<Algorithm, Algorithm> map, Dictionary<SummarySeed, SummarySeed> copies)\n'
         '        {\n'
         '            if (copies.TryGetValue(this, out var cached))\n'
         '                return cached;\n'
         '            var pending = new Stack<(SummarySeed Seed, bool PartsDone)>();\n'
         '            pending.Push((this, false));\n'
         '            while (pending.TryPop(out var frame))\n'
         '            {\n'
         '                var (seed, partsDone) = frame;\n'
         '                if (copies.ContainsKey(seed))\n'
         '                    continue;\n'
         '                if (!partsDone && seed._absorbed is { Count: > 0 } parts)\n'
         '                {\n'
         '                    pending.Push((seed, true));\n'
         '                    for (var i = parts.Count - 1; i >= 0; i--)\n'
         '                        pending.Push((parts[i], false));\n'
         '                    continue;\n'
         '                }\n\n'
         '                var copy = new SummarySeed(seed._requiredAncestorOwnedParameterNames, seed._visiblePropertyDependencyNames,\n'
         '                    ownerQualifiedParameters: seed._ownerQualifiedParameters?.Select(parameter => parameter.Owner is { } owner\n'
         '                        ? new OwnerQualifiedParameter(parameter.Name, map(owner)) : parameter).ToArray());\n'
         '                copy._deferredMember = seed._deferredMember;\n'
         '                copy._orderedHolder = seed._orderedHolder;\n'
         '                if (seed._pendingReferences is { Count: > 0 } references)\n'
         '                {\n'
         '                    var rebound = copy._pendingReferences = new PendingReferenceSet();\n'
         '                    foreach (var reference in references)\n'
         '                        rebound.Add(reference.BoundOwners.Count == 0 ? reference : reference.WithBoundOwners([.. reference.BoundOwners.Select(map)]));\n'
         '                }\n\n'
         '                if (seed._absorbed is { } children)\n'
         '                    foreach (var child in children)\n'
         '                        copy.AbsorbReference(copies[child]);\n'
         '                copies.Add(seed, copy);\n'
         '            }\n\n'
         '            return copies[this];\n'
         '        }\n\n')
g.write()

e = Patch('PropertyExposureResolver.cs')
e.replace('        return root;\n    }\n\n    private sealed class ExposureRun',
          '        PropertyDependencyGraphBuilder.Q1RecordLedger(deferred is not null, run.SettlementLedger);\n'
          '        PropertyDependencyGraphBuilder.Q1Bounds.Add(run.SettlementLedger);\n'
          '        return root;\n    }\n\n    private sealed class ExposureRun')

# Limits experiment: every charge of exposure settlement goes through one named call, so that a work-bound refusal
# can say which charge it stopped at. The charged units, the token and the order are the production ones.
charge = 'PropertyDependencyGraphBuilder.Q1Charge(ledger, '
e.replace('        private void ChargeFrame() => ledger?.Work(SettlementFrameWork);',
          '        private void ChargeFrame() => ' + charge + '"settlement frame (PendingResolution.ChargeFrame)", SettlementFrameWork);')
if sys.argv[2:] != ['e58d2ae4']:  # The parent of the absence-record change has neither charge.
    e.replace('                ledger?.Work(work, cancellationToken);\n            observations?.RecordSettlementAbsenceTest(work, holds);',
              '                ' + charge + '"absence test of a kept settlement (SettlementShare.HoldsFrom)", work, cancellationToken);\n'
              '            observations?.RecordSettlementAbsenceTest(work, holds);')
    e.replace('            ledger?.Work(traversed, cancellationToken);\n            memos.Observations?.RecordSettlementCheckSiteWork(traversed);',
              '            ' + charge + '"check-site lookup (PendingResolution.CheckSite)", traversed, cancellationToken);\n'
              '            memos.Observations?.RecordSettlementCheckSiteWork(traversed);')
e.replace('                ledger?.Work(created, cancellationToken);\n                memos.Observations?.RecordSettlementLiveNameEntries(created, held);',
          '                ' + charge + '"live-read name entries (PendingResolution.CountLiveNameEntries)", created, cancellationToken);\n'
          '                memos.Observations?.RecordSettlementLiveNameEntries(created, held);')
e.replace('            ledger?.Work(units, cancellationToken);\n            memos.Observations?.RecordSettlementLiveReadChecks(units);',
          '            ' + charge + '"validation of a kept live settlement (PendingResolution.LiveReadsStand)", units, cancellationToken);\n'
          '            memos.Observations?.RecordSettlementLiveReadChecks(units);')
e.replace('            ledger?.Work(units, cancellationToken);\n            memos.Observations?.RecordSettlementSeedPartWork(units);',
          '            ' + charge + '"seed-part work (PendingResolution.ChargeSeedPartWork)", units, cancellationToken);\n'
          '            memos.Observations?.RecordSettlementSeedPartWork(units);')
assert 'ledger?.Work(' not in e.text, 'an exposure charge the limits experiment does not name'
# View-specific memo experiment: the bound-owner memberships a settlement reads from its site, the owners it finds on no
# level of the chain, and the settlements whose footprint outgrows SettlementShare.MaxFootprint.
e.before('            reader?.NoteMembership(requirement.Owner, bound);',
         '            PropertyDependencyGraphBuilder.Q1MembershipRead(bound);\n')
if sys.argv[2:] != ['e58d2ae4']:  # The parent of the absence-record change records no missing owner.
    e.before('                reader?.NoteMissingOwner(requirement.Owner);',
             '                PropertyDependencyGraphBuilder.Q1MissingOwnerRead();\n')
e.replace('                if (_footprint.Count == SettlementShare.MaxFootprint)\n                {\n',
          '                if (_footprint.Count == SettlementShare.MaxFootprint)\n                {\n'
          '                    PropertyDependencyGraphBuilder.Q1FootprintOverflow();\n')
e.write()

# View-specific memo experiment: the registered resolved-to-classified pairs, for the occurrence map that Bind uses.
u = Patch('ModuleUnits.cs')
u.after('    internal bool HasCompleted(Algorithm resolved) => _published[(int)ModuleUnitPass.Exposure].ContainsKey(resolved);',
        '\n\n    internal IReadOnlyDictionary<Algorithm, Algorithm> Q1ExposurePairs => _published[(int)ModuleUnitPass.Exposure];')
u.write()

# Limits experiment: a ledger reports the bounds it enforces and the charge a work-bound refusal stopped at, and takes
# the work bound planned for the running materialization (a scratch seam; no host setting moves that bound).
b = Patch('StaticQueryResourceBudget.cs')
b.replace('    private long _work;',
          '    internal readonly PropertyDependencyGraphBuilder.Q1LedgerCell Q1Cell = PropertyDependencyGraphBuilder.Q1LedgerCreated(limits.MaxEvaluations);\n'
          '    internal long Q1StorageBound => limits.MaxStorageUnits;\n'
          '    private long _work;')
b.replace('        if (count <= limits.MaxEvaluations - _work) return;\n        Fail();\n'
          '        throw new StaticQueryLimitExceededException($"The static operation exceeded its work bound ({limits.MaxEvaluations}).", StaticQueryBoundKind.Work);',
          '        if (count <= Q1Cell.Bound - _work) return;\n'
          '        PropertyDependencyGraphBuilder.Q1WorkRefused(this, count);\n        Fail();\n'
          '        throw new StaticQueryLimitExceededException($"The static operation exceeded its work bound ({Q1Cell.Bound}).", StaticQueryBoundKind.Work);')
b.write()

d = Patch('DeferredModuleRegion.cs')
d.after('                Interlocked.Increment(ref _materializationAttempts);',
        '\n                PropertyDependencyGraphBuilder.Q1MaterializationStarted();')
d.write()

s = Patch('CompletedStaticStructures.cs')
s.after('    internal override BodyFacts? Facts(StaticScopeKey key)\n    {',
        '\n        PropertyDependencyGraphBuilder.Q1ReadFacts(this, key);')
s.before('        _resources?.Metadata(6);\n        // A later unit inherits the record and both declaring chains',
         '        PropertyDependencyGraphBuilder.Q1Reaches++;\n')
s.replace('            else if (!ReferenceEquals(existing, key)) _children = _children.SetItem(child, null);',
          '            else if (!ReferenceEquals(existing, key)) { PropertyDependencyGraphBuilder.Q1AmbiguousChildren++; _children = _children.SetItem(child, null); }')
s.before('                    _resources?.Metadata(2);\n                    RetainedStorageUnits += 2;\n                    _alternateChildDeclarations = _alternateChildDeclarations.Add(alternate);',
         '                    PropertyDependencyGraphBuilder.Q1AlternateDeclarations++;\n')
s.write()
print('instrumented', [p.name for p in (g, e, s, b, d, u)])
