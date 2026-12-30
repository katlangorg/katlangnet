import Proofs.M4.HostSmallKeys
import Proofs.M4.HostSmallPlaces

/-! A finite cover obtained from the successful structural survey.
The survey itself precedes the metered validation stage. -/

namespace RustM4.HostRules.Small

open Aeneas.Std katlang_kernel RustM2 Structural ParentGraph
open Admit.Walk (Table Finishes Surveyed)
open Host.Storage (addresses covered)

-- Resolve the imported expression operators to ordinary arithmetic.
local infixl:65 (priority := high) " + " => HAdd.hAdd
local infixl:70 (priority := high) " * " => HMul.hMul

variable {g : graph.Graph} {d : Network} {root p q : Part} {s : admission.order.Order}
    {keep : graph.Instance → Bool} {i j : graph.Instance} {a : graph.Algorithm}
    {e : host.Entry} {xs : List Part} {path : Path} {f : Frame}


theorem cover (small : Short g) (stored : Host.Storage.Stored g)
    (table : Table g d) (here : Admit.start e ∈ d.nodes) :
    ∃ xs keep y ps, Tour d [] [Admit.start e] xs ∧ xs ⊆ d.nodes ∧ xs.length ≤ 24 ∧
      Covers g d (Admit.start e) keep (names g) (keys xs y) ps 1 24 ∧ ps.length ≤ 16 := by
  classical
  obtain ⟨s,_,seq,sv⟩ := Admit.Walk.survey table here
  obtain ⟨xs,tour,one,_⟩ := seq.visit
  have short := length small table here tour one
  let keep := fun i => decide (Listed g d (Admit.start e) i)
  have marks : ∀ i, keep i = true ↔ Listed g d (Admit.start e) i := by simp [keep]
  have fld := field table here sv (fun i => (marks i).trans (sv.listed i).symm)
  obtain ⟨y,low,choices⟩ := contexts small stored table here sv marks
  have height (f : Frame) (seen : Seen g keep (Admit.start e) f) : f.path.length ≤ 1 := by
    rcases choices f seen with empty|same
    · simp [empty]
    rw [same]
    exact low
  obtain ⟨ps,cap,present⟩ := places small fld choices
  refine ⟨xs,keep,y,ps,tour,fun p mem => reached table here ((tour.exact p).mp mem),
    short,⟨marks,fun _ _ _ a => heads a,?_,?_,?_⟩,cap⟩
  · intro f seen
    have mem := (tour.exact f.part).mpr (seen.reached table here).1
    exact ⟨height f seen,cut _ low mem (choices f seen)⟩
  · intro i p label seen hit
    exact (present _).mpr ⟨hit,p,⟨label,seen⟩,rfl⟩
  · intro x mem
    have limit : s.after.val.length ≤ 24 := (seq.same xs tour).length_eq ▸ short
    obtain ⟨one,all⟩ := steps table here sv fld limit height ((present x).mp mem)
    refine ⟨one,?_⟩
    intro t tar
    obtain ⟨spine,next⟩ := all t tar
    exact ⟨spine,fun z route hit => (present z).mpr (next z route hit)⟩

end RustM4.HostRules.Small
