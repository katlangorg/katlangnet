import Proofs.M4.SourceSheetSignatureCostAnalysis
import Proofs.M4.SourceScheduledResolutionRounds

/-! Use the solver's three-layer invariant with the spread bit in
place of the prelude projection. The original proofs of the frame steps
are specialized and checked again by Lean, as in SourceSheetExposureHistory.
No property of prelude equality implies preservation of the bit. -/

namespace RustM4.Sheet.SourceSheetSignatureCost

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution

open Configured.SourceScheduledResolution
open katlang_kernel.«structure» katlang_kernel.«structure».solve

namespace Flag

def Same (z : scope.Scopes) (a : Bool) (f : Facts) := f.spreads = a ∧ Native.Brief z f
def Alike (f t : Facts) := t.spreads = f.spreads ∧ t.summaries = f.summaries

structure Calm (z : scope.Scopes) (a b e : Bool) (s : scope.Scopes) (l : Layers)
    (f : Facts) : Prop where
  spans : ∀ i, Configured.SourceScheduledSettlement.span s i =
    Configured.SourceScheduledSettlement.span z i
  raw : Same z a l.raw
  lower : Same z b l.lower
  here : Same z e f

section
open Lean

private def src := `RustM4.Configured.SourceScheduledResolution.Native
private def dst := `RustM4.Sheet.SourceSheetSignatureCost.Flag

private def target (env : Environment) (n : Name) : Option Name := do
  if n == ``prelude.Prelude then return ``Bool
  if n == ``Facts.prelude then return ``Facts.spreads
  let plain := privateToUserName n
  guard (src.isPrefixOf plain)
  let key := plain.replacePrefix src dst
  if env.contains key then return key
  let some (.thmInfo info) := env.find? n | none
  guard (plain == src ++ `opened_rows || info.type.getUsedConstants.any fun t =>
    [``Native.Same,``Native.Calm,``Native.Alike].contains t)
  return mkPrivateName env key

/-- Replace only the invariant's observation. Preserve the prelude in
actual record construction and in operations on the prelude, so the
transformed proofs still refer to the same kernel functions. -/
private def replace (env : Environment) (e : Lean.Expr) : Lean.Expr :=
  e.replace fun
    | a@(.app (.const n _) _) =>
      if n == ``Facts.mk || n.getPrefix == ``prelude.Prelude then some a else none
    | .const n us => (target env n).map fun t => .const t us
    | _ => none

private def follow : Nat → Name → CoreM Unit
  | 0, n => throwError "solver proof dependencies too deep at {n}"
  | .succ depth, n => do
    let env ← getEnv
    let some key := target env n | return
    if env.contains key then return
    let .thmInfo info ← getConstInfo n | throwError "expected a solver theorem at {n}"
    for dep in info.value.getUsedConstants do
      follow depth dep
    addDecl (.thmDecl {
      «name» := key
      levelParams := info.levelParams
      type := replace env info.type
      value := replace env info.value })

set_option maxHeartbeats 8000000 in
run_cmd do
  Elab.Command.liftCoreM do
    follow 128 ``Native.looped
    let .thmInfo final ← getConstInfo ``Native.finished | throwError "expected finish theorem"
    for dep in final.value.getUsedConstants do
      if privateToUserName dep == src ++ `last_bodies then follow 128 dep
    let .thmInfo info ← getConstInfo ``Native.extended | throwError "expected extension theorem"
    for dep in info.value.getUsedConstants do
      follow 128 dep

end
variable {x y : Facts} {z : scope.Scopes}

private theorem extended {p : prelude.Prelude} {g s} (start : Facts.empty p = .ok x)
    (call : Facts.extend x g s = .ok y) : Same z false y := by
  have blank : x.spreads = false ∧ x.summaries.val = [] := by
    simp only [Facts.empty,opens.Offers.new,scope.Index.new,catalog.Catalog.new,bind_ok] at start
    cases Result.ok_injective start
    exact ⟨rfl,rfl⟩
  rw [Facts.extend] at call
  obtain ⟨⟨v,_,_,_,_,_,_,_,_,_⟩,rows,call⟩ := returned call
  have none := opened_rows x.summaries (by simp [blank.2]) _ rows
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨w,both,call⟩ := returned call
  have init : ∀ {u : Facts}, u.spreads = x.spreads → u.summaries = v →
      Same z false u := fun {u} one two => ⟨one.trans blank.1,fun i y hit => by
    rw [two] at hit
    obtain ⟨a,b⟩ := none y (List.mem_of_getElem? hit)
    exact ⟨by simp [a],by simp [b]⟩⟩
  have held : Same z false w := by
    split at both
    · obtain ⟨_,top,math⟩ := returned both
      have first := fun h => Same.publish (z := z) (a := false) h top
      exact (first (init rfl rfl)).publish math
    cases Result.ok_injective both
    exact init rfl rfl
  obtain ⟨_,_,call⟩ := returned call
  exact enrolled _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ held _ call

theorem projected {o : Opening} (q : Swept o) {m}
    (call : project_final o.s.program q.s q.f q.b = .ok (x,m)) :
    Same o.s.scopes false x := by
  obtain ⟨_,_,load,_⟩ := o.entry.acquired
  have made := (Configured.Absent.configuration load).2.2.2
  rw [Layers.new,o.start.fields.facts,bind_ok] at made
  have layers : o.s.deferred.layers = ⟨o.s.facts,o.s.facts⟩ := by
    rw [o.start.fields.saved]; exact (Result.ok_injective made).symm
  obtain ⟨_,_,_,_,_,_,a,b,c,_,_,_,_,_,_,initial,raw,lower,loop⟩ := q.path
  rw [layers] at raw lower
  have over := looped (z := o.s.scopes) (a := false) (b := false) (e := false)
    o.s.program (alloc.vec.Vec.len o.s.scopes.order) o.s.scopes a ⟨b,c⟩ _ _
    ⟨fun _ => rfl,extended o.start.fields.facts raw,extended o.start.fields.facts lower,
      extended o.start.fields.facts initial⟩ _ loop
  rw [project_final] at call
  obtain ⟨_,_,call⟩ := returned call
  exact last_bodies _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ over.here _ call

end Flag

end RustM4.Sheet.SourceSheetSignatureCost
