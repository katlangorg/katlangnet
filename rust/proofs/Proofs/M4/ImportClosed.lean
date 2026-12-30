import Proofs.M4.ImportTransitive

/-! Each direct import points to a completed unit. Those units keep
their own outgoing edges, so a change elsewhere cannot alter a
completed unit's reachable set or weight. This does not require that
the importing unit itself completed successfully. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel modules.source

def Finished (m : Modules) (j : graph.Unit) :=
  ∃ t, Recorded m j t ∧ t.completed = true

def ChargeList (m : Modules) (u : graph.Unit) (s : Source) :=
  s.closure.val.Nodup ∧ (∀ j, j ∈ s.closure.val ↔ Reaches m u j) ∧
    s.weight.val = (s.closure.val.map (lengthOfUnit m)).sum

structure Closures (m : Modules) : Prop where
  imports : ∀ u s, Recorded m u s → ∀ j ∈ s.imports.val, Finished m j
  exact : ∀ u s, Recorded m u s → s.completed = true → ChargeList m u s

def Retains (m n : Modules) :=
  ∀ j t, Recorded m j t → t.completed = true → Recorded n j t

variable {m n : Modules} {u j : graph.Unit} {s : Source}

theorem Closures.reached (ok : Closures m) (ready : Finished m u) (path : Reaches m u j) :
    Finished m j := by
  induction path with
  | self => exact ready
  | step entry edge _ ih => exact ih (ok.imports _ _ entry _ edge)

theorem Closures.children (ok : Closures m) (entry : Recorded m u s) :
    Descendants m s := by
  intro i hit
  obtain ⟨t,record,ready⟩ := ok.imports _ _ entry i hit
  obtain ⟨_,members,_⟩ := ok.exact i t record ready
  exact ⟨t,record,members,fun j mem =>
    ok.reached ⟨t,record,ready⟩ ((members j).mp mem)⟩

private theorem stable_path (ok : Closures m) (same : Retains m n) (ready : Finished m u) :
    Reaches m u j ↔ Reaches n u j := by
  constructor
  · intro path
    induction path with
    | self => exact .self
    | step entry edge _ ih =>
      obtain ⟨t,get,done⟩ := ready
      cases Option.some.inj (entry.2.symm.trans get.2)
      exact .step (same _ _ entry done) edge (ih (ok.imports _ _ entry _ edge))
  intro path
  induction path with
  | self => exact .self
  | step now edge _ ih =>
    obtain ⟨t,get,done⟩ := ready
    cases Option.some.inj (now.2.symm.trans (same _ _ get done).2)
    exact .step get edge (ih (ok.imports _ _ get _ edge))

theorem Closures.retained (ok : Closures m) (same : Retains m n)
    (entry : Recorded m u s) (done : s.completed = true) : ChargeList n u s := by
  obtain ⟨one,members,amount⟩ := ok.exact _ _ entry done
  have ready : Finished m u := ⟨_,entry,done⟩
  refine ⟨one,fun j => (members j).trans (stable_path ok same ready),?_⟩
  rw [amount]
  congr 1
  apply List.map_congr_left
  intro j hit
  obtain ⟨t,record,yes⟩ := ok.reached ready ((members j).mp hit)
  simp [lengthOfUnit,record.2,(same _ _ record yes).2]

theorem Closures.empty (blank : m.sources.val = []) : Closures m := by
  have no : ∀ u s, ¬ Recorded m u s := by simp [Recorded,blank]
  exact ⟨fun u s h => (no u s h).elim,fun u s h => (no u s h).elim⟩

end RustM4.SourceImage.Imported
