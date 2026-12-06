"""Alias scope identity experiment: patches a scratch copy of the tracked sources (reproduce.ps1 makes the copy).

Usage: python -I instrument.py <repository> <scratch>

Reads the pristine repository text and writes patched copies into <scratch>, so it can be re-run. Every anchor must
occur exactly once. The C# patches route the chase's visit decision and both binding-cell store lookups through
Evaluator.AliasScopeIdentityProbe, and record where C#'s static-end memo and settled route decisions skip a visit or
a route navigation. The Lean patch (6 December 2026) traces the same three decisions of a scratch copy of KatLang.lean
to stderr: every chase visit of `resolveAliasChase`, every store lookup of `aliasBindingCellRecorded` and every
read-only lookup of `valueViewCell?`. All patches are observation-only: every decision is still the production key's,
and every traced definition returns its production value.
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

    def before(self, anchor, inserted):
        self.replace(anchor, inserted + anchor)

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
# The decisions C#'s memos skip (6 December 2026): the static-end memo's early exit (ChaseAlias walks nothing) and its
# jump before a visit (AdvanceStep), recorded as jumps at the alias not visited, and a settled route decision reused at
# a visited alias (AdvanceStep), whose route navigation does not run again.
aliases.replace(
    '            return EvalResult<AliasChaseEnd>.Ok(new AliasChaseEnd(AliasChaseEndKind.Identity, known.End, known.Last));\n',
    '        {\n'
    f'            {probe}.Skip({probe}.EventKind.Jump, ctx.Budget, alias);\n'
    '            return EvalResult<AliasChaseEnd>.Ok(new AliasChaseEnd(AliasChaseEndKind.Identity, known.End, known.Last));\n'
    '        }\n')
aliases.replace(
    '                if (known is { } end && !ReferenceEquals(end.End, step))\n                {\n',
    '                if (known is { } end && !ReferenceEquals(end.End, step))\n                {\n'
    f'                    {probe}.Skip({probe}.EventKind.Jump, frame.Ctx.Budget, step);\n')
aliases.replace(
    '            if (SettledRoute(step, frame.Ctx) is { } settled)\n                return TakeStep(frame, step, settled, out child);\n',
    '            if (SettledRoute(step, frame.Ctx) is { } settled)\n            {\n'
    f'                {probe}.Skip({probe}.EventKind.Reuse, frame.Ctx.Budget, step);\n'
    '                return TakeStep(frame, step, settled, out child);\n'
    '            }\n')
aliases.write()

shutil.copyfile(here / 'AliasScopeIdentityProbe.cs', scratch / 'dotnet/src/KatLang/AliasScopeIdentityProbe.cs')
shutil.copyfile(here / 'AliasScopeIdentityCensus.cs', scratch / 'dotnet/tests/KatLang.Tests/AliasScopeIdentityCensus.cs')

# The host-parent corpus mixes constructed graphs, modified parses and ordinary source controls.
# Record the clean parser root itself so a copied, rewired or reclassified root cannot count as source.
provenance = Patch('dotnet/tests/KatLang.Tests/SourceProvenance.cs')
provenance.replace(
    '        var parsed = Parser.Parse(source);\n        RequireCleanFrontEnd(parsed, source);\n',
    '        var parsed = Parser.Parse(source);\n        RequireCleanFrontEnd(parsed, source);\n'
    '        AliasScopeIdentityCensus.RecordParsedRoot(parsed.Root);\n')
provenance.write()

# --- Lean: a trace of every chase visit and binding-cell store lookup ------------------------------------------------
# Each line is tab-separated: ASI, the kind (V visit, C binding-cell lookup, W value-view lookup), the declaration
# (`callableDeclaration`, so an owned view is its declaration), the alias's own property name or -, the activation of
# every level of the declaring chain innermost first ('.' for none), the flag (V: 1 for a first visit; C and W: 1 when
# the store held the key), then for V the hash of the printed key and the hashes of the visited list, and for C and W
# the cell's address (the new one on a miss of C, - on a miss of W), the hash of the printed cell key and the hash of
# the printed chase key of the alias whose cell it reads (`aliasChaseKey`; a value view keeps the alias's declaration
# and scope).
lean = Patch('lean/KatLang.lean')
lean.before('/-- The RECORDED binding cell of a non-parameter row', '''/-! ### Alias scope identity experiment (scratch instrumentation)

    `docs/design/experiments/alias-scope-identity/instrument.py` inserts these definitions into a scratch copy only.
    Each traces one decision to stderr and returns its production value unchanged. -/

def asiChain (scope : Option ScopeCtx) : String :=
  ",".intercalate ((ScopeCtx.activationChain scope).map fun
    | some n => toString n
    | none => ".")

def asiDecl (a : Algorithm) : String :=
  match PropertyIdentity.callableDeclaration a.declarationId with
  | some id => reprStr id
  | none => "-"

def asiOwn (a : Algorithm) : String :=
  match aliasOwnProperty? a with
  | some p => p.name
  | none => "-"

def asiVisitKey (key : AliasChaseKey) : String := toString (hash (reprStr key))

/-- One chase visit (`resolveAliasChase`): `key` unchanged. -/
def asiVisit (a : Algorithm) (visited : List AliasChaseKey) (key : AliasChaseKey) : AliasChaseKey :=
  let first := if visited.contains key then "0" else "1"
  let active := ",".intercalate (visited.map asiVisitKey)
  dbgTrace ("ASI\\tV\\t" ++ asiDecl a ++ "\\t" ++ asiOwn a ++ "\\t" ++ asiChain a.parent ++ "\\t" ++ first ++ "\\t"
    ++ asiVisitKey key ++ "\\t" ++ active) fun _ => key

/-- One binding-cell store lookup (`C`, `aliasBindingCellRecorded`) or value-view lookup (`W`, `valueViewCell?`):
    `value` unchanged. -/
def asiCell {α : Type} (kind : String) (a : Algorithm) (key : AliasBindingCellKey) (found : Bool)
    (address : Option Nat) (value : α) : α :=
  let flag := if found then "1" else "0"
  let addr := match address with
    | some n => toString n
    | none => "-"
  dbgTrace ("ASI\\t" ++ kind ++ "\\t" ++ asiDecl a ++ "\\t" ++ asiOwn a ++ "\\t" ++ asiChain a.parent ++ "\\t" ++ flag
    ++ "\\t" ++ addr ++ "\\t" ++ toString (hash (reprStr key)) ++ "\\t" ++ asiVisitKey (aliasChaseKey a)) fun _ => value

''')
lean.replace(
    '  match lookupAliasCell key state.aliasCells with\n'
    '  | some address => pure address\n',
    '  match lookupAliasCell key state.aliasCells with\n'
    '  | some address => pure (asiCell "C" wired key true (some address) address)\n')
lean.replace(
    '    modify fun s => { s with aliasCells := (key, address) :: s.aliasCells }\n'
    '    pure address\n',
    '    modify fun s => { s with aliasCells := (key, address) :: s.aliasCells }\n'
    '    pure (asiCell "C" wired key false (some address) address)\n')
lean.replace(
    '      pure (lookupAliasCell (aliasBindingCellKey a ctx state) state.aliasCells)\n',
    '      let asiKey := aliasBindingCellKey a ctx state\n'
    '      let found := lookupAliasCell asiKey state.aliasCells\n'
    '      pure (asiCell "W" a asiKey found.isSome found found)\n')
lean.replace('        let key := aliasChaseKey a\n', '        let key := asiVisit a visited (aliasChaseKey a)\n')
lean.write()
for name in ('lakefile.lean', 'lean-toolchain', 'lake-manifest.json'):
    shutil.copyfile(repo / 'lean' / name, scratch / 'lean' / name)
print('instrumented', scratch)
