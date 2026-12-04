"""Alias scope identity experiment: patches a scratch copy of the tracked sources (reproduce.ps1 makes the copy).

Usage: python -I instrument.py <repository> <scratch>

Reads the pristine repository text and writes patched copies into <scratch>, so it can be re-run. Every anchor must
occur exactly once. The patches route the chase's visit decision and both binding-cell store lookups through
Evaluator.AliasScopeIdentityProbe. They are observation-only: every decision is still the production key's. Lean is
not patched; the Lean phase runs against the repository's own build.
"""
from pathlib import Path
import shutil
import sys

repo = Path(sys.argv[1])
scratch = Path(sys.argv[2])
here = Path(__file__).resolve().parent


class Patch:
    def __init__(self, relative):
        self.relative = relative
        self.text = (repo / relative).read_text(encoding='utf-8-sig')

    def replace(self, before, after):
        count = self.text.count(before)
        assert count == 1, (self.relative, count, before)
        self.text = self.text.replace(before, after)

    def write(self):
        target = scratch / self.relative
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(self.text, encoding='utf-8', newline='\n')


probe = 'AliasScopeIdentityProbe'
aliases = Patch('dotnet/src/KatLang/Evaluator.Aliases.cs')
# Snapshot the actual set immediately before its production Add, after any nested-frame unwind.
aliases.replace(
    '            if (!frame.Visited!.Add(visit))\n',
    f'            if (!{probe}.Visit(frame.Ctx.Budget, (Algorithm.Alias)frame.Current, frame.Visited!, visit))\n')
# AliasBindingCell: the first lookup decides hit or miss; the second one only catches a race.
aliases.replace(
    '            if (cells.TryGetValue(key, out var known)) return known;\n',
    f'            if (cells.TryGetValue(key, out var known)) {{ {probe}.Cell({probe}.EventKind.Cell, wired, ctx, key, true); return known; }}\n'
    f'        {probe}.Cell({probe}.EventKind.Cell, wired, ctx, key, false);\n')
aliases.replace(
    '            if (cells.TryGetValue(key, out var raced)) return raced;\n',
    f'            if (cells.TryGetValue(key, out var raced)) {{ Interlocked.Increment(ref {probe}.Races); return raced; }}\n')
aliases.replace(
    '            cells.TryAdd(key, created);\n',
    f'            if (cells.TryAdd(key, created)) {probe}.Cell({probe}.EventKind.Established, wired, ctx, key, true);\n')
# ValueViewCell: a read-only lookup under the same key.
aliases.replace(
    '            return cells.TryGetValue(key, out var cell) ? cell : null;\n',
    '        {\n'
    '            var found = cells.TryGetValue(key, out var cell);\n'
    f'            {probe}.Cell({probe}.EventKind.ViewCell, algorithm, ctx, key, found);\n'
    '            return found ? cell : null;\n'
    '        }\n')
aliases.write()

shutil.copyfile(here / 'AliasScopeIdentityProbe.cs', scratch / 'dotnet/src/KatLang/AliasScopeIdentityProbe.cs')
shutil.copyfile(here / 'AliasScopeIdentityCensus.cs', scratch / 'dotnet/tests/KatLang.Tests/AliasScopeIdentityCensus.cs')
print('instrumented', scratch)
