import Proofs.M4.ImportReceipt

/-! A parent is still being processed when a child is spliced. Its
first splice therefore comes later. The same condition covers a
previously cached child without ordering units by their allocation. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel modules.source modules.acquire

def SpliceOrder (es : List Splice) :=
  ∃ order : graph.Unit → Nat, ∀ e ∈ es, order e.unit < order e.owner

def SpliceSites (m : Modules) (r : lower.Region) (d : raw.Document) :=
  ∀ e ∈ m.splices.val,
    if e.owner = 0#usize then SourceImage.Address r d e.written
    else ∃ s base, Recorded m e.owner s ∧ s.region = some base ∧
      SourceImage.Address base s.tree e.written

variable {m n : Modules} {region : lower.Region} {d : raw.Document} {s : Source}
    {l b : Loader} {req : Request} {u : graph.Unit} {cached : Bool}

theorem SpliceOrder.empty : SpliceOrder [] := ⟨fun _ => 0,by simp⟩

theorem SpliceOrder.splice (ordered : SpliceOrder l.state.splices.val)
    (openParent : ¬∃ e ∈ l.state.splices.val, e.unit = req.context.owner)
    (other : u ≠ req.context.owner) (step : Receipt l b req u cached) :
    SpliceOrder b.state.splices.val := by
  obtain ⟨order,valid⟩ := ordered
  obtain ⟨spl,rfl,log⟩ := step
  let j := req.context.owner
  let next := fun x => if x = j then order j + order u + 1 else order x
  refine ⟨next,?_⟩
  change ∀ e ∈ spl.val, _
  rw [log]
  intro e mem
  rcases List.mem_append.mp mem with old|here
  · have ne : e.unit ≠ j := fun eq => openParent ⟨e,old,eq⟩
    have le : order e.owner ≤ next e.owner := by
      unfold next
      split
      · rename_i eq
        rw [eq]
        omega
      exact Nat.le_refl _
    have eq : next e.unit = order e.unit := ite_eq_right ne
    rw [eq]
    exact Nat.lt_of_lt_of_le (valid e old) le
  obtain rfl := List.mem_singleton.mp here
  change next u < next j
  change u ≠ j at other
  simp only [next,ite_eq_right other,ite_eq_left rfl]
  omega

theorem SpliceSites.fresh (sites : SpliceSites m region d) (known : Events m) (ok : ExactImports m)
    (add : n.sources.val = m.sources.val ++ [s]) (log : n.splices = m.splices)
    (blank : s.imports.val = []) : ExactImports n := by
  have keep {i x} (entry : Recorded m i x) : Recorded n i x := by
    have lt := (List.getElem?_eq_some_iff.mp entry.2).choose
    exact ⟨entry.1,by rw [add,List.getElem?_append_left lt]; exact entry.2⟩
  intro i x read
  rw [direct_preserved known log (fun _ _ _ old => ⟨_,keep old,rfl⟩)]
  have get := read.2
  rw [add] at get
  by_cases small : i.val - 1 < m.sources.val.length
  · exact ok i x ⟨read.1,by rwa [List.getElem?_append_left small] at get⟩
  rw [List.getElem?_append_right (by omega)] at get
  have eq := List.mem_singleton.mp (List.mem_of_getElem? get)
  rw [eq,blank]
  symm
  unfold direct
  rw [List.filterMap_eq_nil_iff]
  intro e mem
  have diff : e.owner ≠ i := by
    intro same
    have placed := sites e mem
    rw [same,ite_eq_right read.1] at placed
    obtain ⟨_,_,entry,_⟩ := placed
    exact small (List.getElem?_eq_some_iff.mp entry.2).choose
  exact ite_eq_right diff

theorem SpliceSites.imports (sites : SpliceSites m region d) (ordered : SpliceOrder m.splices.val)
    (ok : ExactImports m) (saved : Closures m) : Imports m region d := by
  obtain ⟨order,valid⟩ := ordered
  exact ok.imports saved order fun e mem => ⟨valid e mem,sites e mem⟩

end RustM4.SourceImage.Imported
