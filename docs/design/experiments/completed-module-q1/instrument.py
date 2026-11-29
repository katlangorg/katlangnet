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
g.write()

e = Patch('PropertyExposureResolver.cs')
e.replace('        return root;\n    }\n\n    private sealed class ExposureRun',
          '        PropertyDependencyGraphBuilder.Q1RecordLedger(deferred is not null, run.SettlementLedger);\n'
          '        return root;\n    }\n\n    private sealed class ExposureRun')
e.write()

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
print('instrumented', [p.name for p in (g, e, s)])
