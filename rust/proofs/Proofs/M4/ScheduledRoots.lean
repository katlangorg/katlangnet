import Proofs.M4.ModuleStart

/-! Common work remaining for both loading modes. Reaching the
root requires a clear meter and an actual successful preflight.
A failure of either check supplies its own completion. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel Ownership SourceImage

def ScheduledRoots : Prop :=
  ∀ t cap profile ops policy inputs, CallerTables.Fits ops inputs → ¬Loading.Over t inputs →
    ∀ d l i, parser.parse t cap profile = .ok d → d.root = some i →
      acquire t d profile ops policy inputs = .ok l →
      Acquired t d profile ops inputs l → Edges l.program → Entered l policy →
        ∃ z, complete l = .ok z

theorem starts (start : ModuleStart) :
    Scheduled ∧ WithRoot ↔ ScheduledRoots := by
  constructor
  · rintro ⟨single,resources⟩ t cap profile ops policy inputs fit within d l i read root run _ _ live
    cases inputs with
    | none => exact single _ _ _ _ _ fit d l i read root run live.1 live.2.2
    | some table =>
      obtain ⟨_,a,load,done⟩ := resources t cap profile ops policy table fit within d read (by simp [root])
      cases Result.ok_injective (load.symm.trans run)
      exact ⟨a,done⟩
  intro work
  constructor
  · intro t cap profile ops policy fit d l i read root run clear measure
    have within : ¬Loading.Over t none := by simp [Loading.Over]
    obtain ⟨image,edges⟩ := start.addresses read fit within (by simp [root]) run
    exact work _ _ _ _ _ _ fit within d l i read root run image edges
      ⟨clear,(Absent.configuration run).2.1,measure⟩
  intro t cap profile ops policy table fit within d read root
  obtain ⟨l,run⟩ := start.acquire t cap profile ops policy table fit within d read root
  obtain ⟨image,edges⟩ := start.addresses read fit within root run
  rcases after_load read fit run image edges with live | ⟨z,done,_⟩
  · obtain ⟨i,get⟩ := Option.ne_none_iff_exists'.mp root
    obtain ⟨z,done⟩ := work _ _ _ _ _ _ fit within d l i read get run image edges live
    exact ⟨l,z,run,done⟩
  exact ⟨l,z,run,done⟩

theorem progress_from_load (start : ModuleStart) :
    Completion.SourceProgress ↔ Supports ∧ ScheduledRoots ∧ RootArms := by
  rw [roots,starts start]

end RustM4.Configured
