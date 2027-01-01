import Proofs.M4.SourceScheduledReadingsHushRewriting
import Proofs.M4.SourceScheduledReadingsResolved
import Proofs.M4.MeterStorage
import Proofs.M4.PreludeOrigin
import Proofs.M4.SourceScheduledTablesAcquire

/-! In a rewritten program, a body whose kind has no output of its own has no
rows. It keeps the empty row that the program started with. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas.Std katlang_kernel SourceAdmission.SourceBranches
open SourceScheduledChecks (Stood)

/-- The first row of an acquired program is empty. -/
theorem acquired_first {l : Loaded} (h : Schedule.Input l) :
    ∃ v, l.program.rows.val[0]? = some v ∧ v.val = [] := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,read,_,_,source,_⟩ := h
  exact (source.reserved read ParserRoom.Meter.parser_storage).rows

/-- No body of an acquired program is an alias, and a family starts empty. -/
theorem acquired_mute {l : Loaded} (h : Schedule.Input l) : Mute l.program := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,run,_⟩ := h
  intro x hit flat
  obtain ⟨family,direct⟩ := (SourceScheduledTables.acquired_names run).2 x hit
  cases kind : x.kind with
  | Family => rw [family kind]; rfl
  | Alias n u v => exact absurd kind (direct n u v)
  | _ => simp [rowed,kind] at flat

/-- The detection, the selection and the rewriting keep the empty row apart. -/
theorem rewritten_quiet {l : Loaded} {a b : Analysis} (h : Stood l a b)
    (full : b.rewrites.complete = true) : Quiet a.program b.program := by
  obtain ⟨k,m,g,t,p,n,state⟩ := rewrote h full
  obtain ⟨x,_,clean,stop⟩ := state.mapped
  have one : Quiet a.program g := by
    by_cases fine : m.failure = none
    · exact (Hush.overlay_Map_detect ..).run _ (clean fine)
    · rw [(stop fine).2]
      exact .refl _
  have two : Quiet g p := by
    by_cases fine : a.structural = none
    · exact (Hush.signature_complete ..).run _ (state.chosen.1 fine)
    · rw [(state.chosen.2 fine).1]
      exact .refl _
  exact one.trans (two.trans ((Hush.rewrite_apply ..).run _ state.rewrote))

theorem rewritten_silent {l : Loaded} {a b : Analysis} (h : Stood l a b)
    (full : b.rewrites.complete = true) :
    ∀ x ∈ b.program.bodies.val, rowed x.kind = false →
      ∀ v, b.program.rows.val[x.output.val]? = some v → v.val = [] := by
  obtain ⟨first,at_,empty⟩ := acquired_first h.input
  have same := h.origin.1
  have bare : Bare b.program := by
    intro v read
    obtain ⟨more,grown⟩ := h.facts.rows
    rw [←grown,List.getElem?_append_left (by rw [same]; exact (List.getElem?_eq_some_iff.mp at_).choose),
      same,at_] at read
    cases read
    exact empty
  obtain ⟨_,mute⟩ := rewritten_quiet h full bare
  intro x hit flat v read
  rw [mute (by rw [same]; exact acquired_mute h.input) x hit flat] at read
  exact bare v read

end RustM4.Configured.SourceScheduledReadings
