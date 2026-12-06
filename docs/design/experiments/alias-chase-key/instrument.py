"""Alias chase key experiment: patches a scratch copy of the tracked sources (reproduce.ps1 makes the copy).

Usage: python -I instrument.py <repository> <scratch>

Reads the pristine repository text and writes patched copies into <scratch>, so it can be re-run. Every anchor must
occur exactly once. The C# patches route the chase's two key decisions through Evaluator.AliasChaseKeyProbe and add
the mutant arm's key component. The Lean patch traces every chase visit of KatLang.lean; it rebuilds the former
host prefix from the base model's encoder because hostKeyPrefix is now defined in the proof library
(KatLangArityLaws/HostScopeIdentity.lean), which KatLang.lean cannot import. All patches are
observation-only: the chase still decides by the production key unless ALIAS_CHASE_KEY_MODE=chain selects the C#
mutant arm.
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

    def after(self, anchor, inserted):
        self.replace(anchor, anchor + inserted)

    def write(self):
        target = scratch / self.relative
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(self.text, encoding='utf-8', newline='\n')


# --- C#: the chase's visit and resume decisions -------------------------------------------------------------------
aliases = Patch('dotnet/src/KatLang/Evaluator.Aliases.cs')
aliases.replace(
    '    private readonly record struct AliasChaseVisit(DeclarationIdentity? Declaration, StructuralOwnerIdentity Scope, ParameterActivation? Activation)\n'
    '    {\n'
    '        public static AliasChaseVisit Of(Algorithm.Alias step)\n'
    '            => new(step.Declaration, StructuralOwnerIdentity.FromScope(step.Parent), AliasMemoOwner(step));\n'
    '    }\n',
    '    private readonly record struct AliasChaseVisit(DeclarationIdentity? Declaration, StructuralOwnerIdentity Scope, ParameterActivation? Activation,\n'
    '        AliasChaseKeyProbe.ChainKey? Chain = null)\n'
    '    {\n'
    '        public static AliasChaseVisit Of(Algorithm.Alias step)\n'
    '            => new(step.Declaration, StructuralOwnerIdentity.FromScope(step.Parent), AliasMemoOwner(step),\n'
    '                AliasChaseKeyProbe.FullChain ? new AliasChaseKeyProbe.ChainKey(AliasChaseKeyProbe.ChainOf(step.Parent)) : null);\n'
    '    }\n')
aliases.replace(
    '            if (!Visit(frame, AliasChaseVisit.Of(step)))\n'
    '                return Finish(frame, AliasCycleError(step));\n',
    '            if (!AliasChaseKeyProbe.Observe(frame.Ctx.Budget, step, Visit(frame, AliasChaseVisit.Of(step))))\n'
    '                return Finish(frame, AliasCycleError(step));\n')
aliases.replace(
    '|| AliasChaseVisit.Of(alias) != AliasChaseVisit.Of(_rootAlias) ||',
    '|| !AliasChaseKeyProbe.SameResumeKey(alias, _rootAlias!) ||')
aliases.write()

# A fresh activation for the control (never a scope's activation in a run).
activations = Patch('dotnet/src/KatLang/Evaluator.LexicalActivations.cs')
activations.after(
    '    internal static ParameterActivation Unbound { get; } = new([], [], new object(), serial: 0);\n',
    '\n    internal static ParameterActivation ProbeActivation(long serial) => new([], [], new object(), serial);\n')
activations.write()

shutil.copyfile(here / 'AliasChaseKeyProbe.cs', scratch / 'dotnet/src/KatLang/AliasChaseKeyProbe.cs')
shutil.copyfile(here / 'AliasChaseKeyCensus.cs', scratch / 'dotnet/tests/KatLang.Tests/AliasChaseKeyCensus.cs')

# --- Lean: a trace of every chase visit ---------------------------------------------------------------------------
lean = Patch('lean/KatLang.lean')
lean.before('/-- THE ALIAS\'S OWN PROPERTY (ALIAS-CELL-LIFETIME)', '''/-- Alias chase key experiment: C#'s activation component, the nearest activation of the chain. -/
def akeyNearest : Option ScopeCtx -> Option Nat
  | none => none
  | some (.mk _ _ _ _ _ _ (some k) _) => some k
  | some (.mk parent _ _ _ _ _ none _) => akeyNearest parent

/-- Alias chase key experiment: the former textual host component, the body of `hostKeyPrefix` at the
    experiment's revision. `hostKeyPrefix` now lives in the proof library, which `KatLang.lean` cannot
    import, so the patch carries the calculation itself. -/
def akeyHostKeyPrefix (chain : List (Option Nat)) : String :=
  String.ofList (hostMarksKeyChars (hostMarks 0 chain)) ++ "@"

/-- Alias chase key experiment: `aliasChaseKey` with the nearest activation in place of the chain. -/
def akeyNearestKey (a : Algorithm) : String :=
  akeyHostKeyPrefix (ScopeCtx.hostChainOf a.parent) ++
    (akeyHostKeyPrefix (ScopeCtx.componentChainOf a.parent) ++
      (reprStr (PropertyIdentity.callableDeclaration a.declarationId) ++ "@" ++ reprStr (a.parent.map cacheScopeShape)
        ++ "@" ++ reprStr (akeyNearest a.parent))) ++
    (match a.declarationId with
     | some _ => ""
     | none => "#" ++ reprStr (cacheAlgorithmShape a))

/-- Alias chase key experiment: the first activated level of a chain with a fresh activation, or none. -/
def akeyChangeFirstActivated : Option ScopeCtx -> Option ScopeCtx
  | none => none
  | some (.mk parent ps op props out br (some k) id) => some (.mk parent ps op props out br (some (k + 1000000)) id)
  | some (.mk parent ps op props out br none id) =>
      (akeyChangeFirstActivated parent).map fun p => .mk (some p) ps op props out br none id

/-- Alias chase key experiment: the chain above the nearest activation, changed: its first activated level gets a
    fresh activation, or, when none is activated, the level right above the nearest one does. -/
def akeyChangeAbove : Option ScopeCtx -> Option ScopeCtx
  | none => none
  | some (.mk parent ps op props out br act id) =>
      match akeyChangeFirstActivated (some (.mk parent ps op props out br act id)) with
      | some changed => some changed
      | none => some (.mk parent ps op props out br (some 2000000) id)

/-- Alias chase key experiment, THE CONTROL: the declaring chain with the nearest activated level kept and one outer
    activation changed, or none when the chain has no activation or nothing above its nearest one. -/
def akeyControl : Option ScopeCtx -> Option ScopeCtx
  | none => none
  | some (.mk parent ps op props out br (some k) id) =>
      (akeyChangeAbove parent).map fun p => .mk (some p) ps op props out br (some k) id
  | some (.mk parent ps op props out br none id) =>
      (akeyControl parent).map fun p => .mk (some p) ps op props out br none id

/-- Alias chase key experiment: traces one chase visit and returns `key` unchanged. -/
def akeyTrace (a : Algorithm) (visited : List String) (key : String) : String :=
  let nearestKey := akeyNearestKey a
  let control := match akeyControl a.parent with
    | none => "ctl=none"
    | some p =>
        let c := a.withParent (some p)
        s!"ctl=lean:{aliasChaseKey c != key},nearest:{akeyNearestKey c == nearestKey}"
  dbgTrace s!"AKEY {hash key} {hash nearestKey} {visited.contains key} {reprStr (ScopeCtx.activationChain a.parent)} {reprStr (akeyNearest a.parent)} {control}" fun _ => key

''')
lean.replace('        let key := aliasChaseKey a\n', '        let key := akeyTrace a visited (aliasChaseKey a)\n')
lean.write()
for name in ('lakefile.lean', 'lean-toolchain', 'lake-manifest.json'):
    shutil.copyfile(repo / 'lean' / name, scratch / 'lean' / name)
print('instrumented', scratch)
