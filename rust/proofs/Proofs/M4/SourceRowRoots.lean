import Proofs.M4.SourceRowEdit
import Proofs.M4.SourceRootOwners

/-! A module root can receive many references after cache hits.
Remember the absence of an assignment at the root itself, even
while the loader is still processing the module's own imports. -/

namespace RustM4.SourceAdmission.SourceBranches.LoadedRows

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported modules.acquire

def Unassigned (g : graph.Graph) (i : graph.Instance) :=
  ∃ a, g.bodies.val[i.val]? = some a ∧ a.assignment = none

structure Tables (l : Loader) (g : graph.Graph) (units : List graph.Unit) : Prop where
  paid : Paid g
  roots : ∀ u ∈ units, ∃ s i, Recorded l.state u s ∧ s.root = some i ∧ Unassigned g i

variable {l k : Loader} {g h : graph.Graph} {units : List graph.Unit} {x : Step}
  {i j : graph.Instance} {u : graph.Unit} {s : modules.source.Source}

theorem Unassigned.preserved (ok : Unassigned g i) (keep : Preserved g h) : Unassigned h i := by
  obtain ⟨a,read,blank⟩ := ok
  exact ⟨a,keep.2.2.1 _ _ read,blank⟩

theorem Unassigned.mark {unit} (ok : Unassigned g i) (edit : Marked g h j unit) :
    Unassigned h i := by
  obtain ⟨b,bs,hit,rfl,set⟩ := edit
  obtain ⟨a,read,blank⟩ := ok
  change ∃ v, bs.val[i.val]? = some v ∧ v.assignment = none
  rw [set]
  by_cases same : j.val = i.val
  · rw [←same,List.getElem?_set_self (List.getElem?_eq_some_iff.mp hit).choose]
    rw [←same] at read
    cases Option.some.inj (hit.symm.trans read)
    exact ⟨_,rfl,by cases unit <;> exact blank⟩
  rw [List.getElem?_set_ne same]
  exact ⟨a,read,blank⟩

theorem Tables.retain (prior : Tables l g units) (later : RetainedBy l k x) :
    Tables k g units := by
  refine ⟨prior.paid,?_⟩
  intro v mem
  obtain ⟨a,id,entry,root,free⟩ := prior.roots v mem
  obtain ⟨b,read,same⟩ := later.sources v a entry
  exact ⟨b,id,read,same.root.trans root,free⟩

private theorem Tables.mark {unit} (prior : Tables l g units) (edit : Marked g h i unit) :
    Tables l h units := by
  refine ⟨prior.paid.mark edit,?_⟩
  intro v mem
  obtain ⟨a,id,entry,root,free⟩ := prior.roots v mem
  exact ⟨a,id,entry,root,free.mark edit⟩

theorem Tables.flags {ps} (prior : Tables l g units) (marks : SourceImage.Flags g ps h) :
    Tables l h units := by
  induction marks with
  | none => exact prior
  | next edit _ ih => exact ih (prior.mark edit)

theorem Tables.splice {node holder} (prior : Tables l g units)
    (entry : Recorded l.state u s) (root : s.root = some i) (mem : u ∈ units)
    (edit : Replacement g h node holder i) : Tables l h units := by
  obtain ⟨t,id,hit,known,free⟩ := prior.roots u mem
  cases Option.some.inj (entry.2.symm.trans hit.2)
  cases Option.some.inj (root.symm.trans known)
  obtain ⟨a,get,blank⟩ := free
  have clear : ¬Access.Placement.Holder g i.val := by
    rintro ⟨b,find⟩
    simp [get,blank] at find
  refine ⟨prior.paid.splice clear edit,?_⟩
  cases holder <;> obtain ⟨_,_,_,rfl,_⟩ := edit <;> exact prior.roots

end RustM4.SourceAdmission.SourceBranches.LoadedRows
