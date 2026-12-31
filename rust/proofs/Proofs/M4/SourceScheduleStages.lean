import Proofs.M4.ScheduledRoots
import Proofs.M4.TerminalNotices

/-! Totality on the active source route. Each stage receives only
states reached through calls to the extracted code. The loader has
already accounted for early refusal. Later stages must still return
if settlement, rewriting or exposure sets a limit. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel Ownership SourceImage

/-- Reaching an entered root through either loading mode. -/
def Input (l : Loaded) : Prop :=
  ∃ t cap profile ops policy inputs d i, CallerTables.Fits ops inputs ∧ ¬Loading.Over t inputs ∧
    parser.parse t cap profile = .ok d ∧ d.root = some i ∧
    acquire t d profile ops policy inputs = .ok l ∧
    Acquired t d profile ops inputs l ∧ Edges l.program ∧ Entered l policy

def Opening : Prop :=
  ∀ l, Input l → ∃ a old, katlang_kernel.begin l = .ok (a,old,l.root)

def Resolution : Prop :=
  ∀ l, Input l → ∀ a old, katlang_kernel.begin l = .ok (a,old,l.root) →
    ∃ b, resolve a l.root = .ok b

def Resolved (l : Loaded) (b : Analysis) : Prop :=
  Input l ∧ ∃ a old, katlang_kernel.begin l = .ok (a,old,l.root) ∧ resolve a l.root = .ok b

/-- The operations between resolution and exposure in passes. In
particular, the structural check here is on the identified graph. -/
def Checked (b c : Analysis) (selected : Bool) : Prop :=
  ∃ d g o r s t,
    (if core.option.Option.is_none b.meter.failure then
      materialization.Deferred.identify b.deferred b.program b.scopes
        (Array.to_slice (Aeneas.Std.Array.empty host.Access))
     else Result.ok (b.deferred,b.program)) = .ok (d,g) ∧
    (if core.option.Option.is_none b.structural then
       if core.option.Option.is_none b.meter.failure then preflight.source g b.root false
       else Result.ok b.structural
     else Result.ok b.structural) = .ok o ∧
    (if b.rewrites.complete then Result.ok (b.reports,decide (¬b.reports.refused = true))
     else Result.ok (b.reports,false)) = .ok (r,selected) ∧
    (if core.option.Option.is_none o then
       if core.option.Option.is_none b.meter.failure then do
         let v ← scope.Scopes.complete b.scopes g
         let u ← reports.validation.Reports.validate r g v b.facts selected
         Result.ok (v,u)
       else Result.ok (b.scopes,r)
     else Result.ok (b.scopes,r)) = .ok (s,t) ∧
    c = {b with deferred := d, program := g, scopes := s, structural := o, reports := t}

def Validation : Prop :=
  ∀ l b, Resolved l b → ∃ c selected, Checked b c selected

def Classification : Prop :=
  ∀ l b, Resolved l b → ∀ c selected, Checked b c selected →
    ∃ x, classify c selected = .ok x

def Publication : Prop :=
  ∀ l, Input l → ∀ a, passes l = .ok a → ∃ z, publish a = .ok z

private theorem terminal (a : Analysis) : ∃ y, conclude a = .ok y := by
  obtain ⟨_,result,_⟩ := concluded a
  exact ⟨_,result⟩

private theorem finish {l a old b c selected x}
    (first : katlang_kernel.begin l = .ok (a,old,l.root))
    (solve : resolve a l.root = .ok b)
    (checked : Checked b c selected)
    (expose : classify c selected = .ok x) :
    ∃ y, passes l = .ok y := by
  obtain ⟨d,g,o,r,s,t,identify,measure,pick,validate,rfl⟩ := checked
  rw [passes,first,bind_ok]
  simp only [uncurry_apply_pair,solve,bind_ok,lift,identify,measure,pick,validate,expose]
  obtain ⟨root,m,restore⟩ : ∃ root m,
      (if core.option.Option.is_some x.structural then
         Result.ok (some l.deferred.recovery,x.meter)
       else do
         let root ← if core.option.Option.is_some x.meter.failure then
           Result.ok (some l.deferred.recovery) else Result.ok x.root
         Result.ok (root,x.meter)) = .ok (root,m) := by
    split
    · exact ⟨_,_,rfl⟩
    split <;> rw [bind_ok] <;> exact ⟨_,_,rfl⟩
  rw [restore,bind_ok]
  cases old <;> simp only [uncurry_apply_pair,bind_ok]
  all_goals
    change ∃ y, conclude _ = .ok y
    exact terminal _

/-- Totality of the five production stages suffices, even if a stage
reports a refusal or a limit. No premise concerns the reporting tail. -/
theorem stages (start : Opening) (solve : Resolution) (check : Validation)
    (expose : Classification) (save : Publication) : ScheduledRoots := by
  intro t cap profile ops policy inputs fit legal d l i parse root run image edges live
  have source : Input l :=
    ⟨t,cap,profile,ops,policy,inputs,d,i,fit,legal,parse,root,run,image,edges,live⟩
  obtain ⟨a,old,first⟩ := start l source
  obtain ⟨b,step⟩ := solve l source a old first
  have ready : Resolved l b := ⟨source,a,old,first,step⟩
  obtain ⟨c,selected,ok⟩ := check l b ready
  obtain ⟨x,call⟩ := expose l b ready c selected ok
  obtain ⟨y,pass⟩ := finish first step ok call
  rw [complete,pass,bind_ok]
  exact save l source y pass

end RustM4.Configured.Schedule
