import Proofs.M4.ImportAccept
import Proofs.M4.ImportFiles

/-! A successful fetch has already appended its URL to the request
log. A saved response uses that last request, even on a syntax error.
Earlier failed requests need not have contributed any source. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel modules.acquire

variable {rs : List Resource} {cap : Usize} {profile : reader.Profile}
  {base g : graph.Graph} {l : Loader} {units : List graph.Unit} {v : Sources}
  {s t : modules.source.Source} {text : RustM2.Vec U16}

private theorem from_log {j} (insert : v.val = l.state.sources.val ++ [s])
    (now : Recorded (logged l text v).state j t) : t = s ∨ Recorded l.state j t := by
  have get : v.val[j.val - 1]? = some t := now.2
  rw [insert] at get
  by_cases earlier : j.val - 1 < l.state.sources.val.length
  · rw [List.getElem?_append_left earlier] at get
    exact .inr ⟨now.1,get⟩
  rw [List.getElem?_append_right (Nat.le_of_not_gt earlier)] at get
  exact .inl (List.mem_singleton.mp (List.mem_of_getElem? get))

theorem Files.received (old : Files rs cap profile base l.state g units)
    (last : ∃ prior, l.state.requests.val = prior ++ [s.url] ∧
      (l.state.sources.val.map (·.url)).Sublist prior)
    (space : l.state.sources.val.length < Usize.max)
    (insert : v.val = l.state.sources.val ++ [s])
    (read : Parsed rs g cap profile s) (blank : s.root = none) (pending : s.completed = false) :
    Files rs cap profile base (logged l text v).state g units := by
  have more := (added (text := text) space insert).2
  refine ⟨more.history old.history,?_,?_,?_,?_⟩
  · obtain ⟨prior,eq,before⟩ := last
    change (v.val.map (·.url)).Sublist l.state.requests.val
    rw [eq,insert,List.map_append,List.map_singleton]
    exact before.append_right _
  · intro x hit
    change x ∈ v.val at hit
    rw [insert,List.mem_append,List.mem_singleton] at hit
    rcases hit with seen|rfl
    · exact old.parsed x seen
    exact read
  · intro j x now ready
    rcases from_log insert now with rfl|prior
    · simp [blank] at ready
    exact old.rooted _ _ prior ready
  intro i j x y one two eq first second
  rcases from_log insert one with rfl|p
  · simp [pending] at first
  rcases from_log insert two with rfl|q
  · simp [pending] at second
  exact old.unique i j x y p q eq first second

end RustM4.SourceImage.Imported
