import Proofs.M4.SourceGraphAccess

/-! A member can acquire a different singleton output only by pointing
to an inferred body. Output addresses of earlier inferred bodies can
be read back through later installations. Outputs of a newly installed
inferred root are in its discovery region. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Discovery

def Gives (g : graph.Graph) (id : graph.Instance) (n : graph.Node) : Prop :=
  ∃ a rows, g.bodies.val[id.val]? = some a ∧ a.kind = .Inferred ∧
    g.rows.val[a.output.val]? = some rows ∧ n ∈ rows.val

structure RetainsOutputs (g h : graph.Graph) : Prop where
  size : g.bodies.val.length ≤ h.bodies.val.length
  back : ∀ i : graph.Instance, i.val < g.bodies.val.length → ∀ n, Gives h i n → Gives g i n

variable {g h v : graph.Graph} {i : graph.Instance} {n : graph.Node}

theorem Gives.inside (row : Gives g i n) (edges : Ownership.Edges g) :
    n.val < g.nodes.val.length := by
  obtain ⟨_,_,_,_,read,mem⟩ := row
  exact edges.rows _ (List.mem_of_getElem? read) n mem

theorem Gives.fresh (row : Gives h i n) (region : Region g h i) :
    g.nodes.val.length ≤ n.val := by
  obtain ⟨a,rows,body,kind,read,mem⟩ := row
  apply region.fresh (.row n)
  apply Needed.next (.body body) .start
  change Job.row n ∈ contents h a
  rw [contents,kind]
  exact List.mem_append_right _ (List.mem_append_right _ (by simpa [rowJobs,read] using mem))

namespace RetainsOutputs

theorem trans (first : RetainsOutputs g h) (later : RetainsOutputs h v) :
    RetainsOutputs g v :=
  ⟨first.size.trans later.size,fun j low n row =>
    first.back j low n (later.back j (low.trans_le first.size) n row)⟩

theorem preserved (edges : Ownership.Edges g) (stay : Preserved g h) :
    RetainsOutputs g h := by
  have bodies := stay.2.2.1
  have rows := stay.2.2.2.2.1
  constructor
  · by_contra! less
    have read := bodies _ _ (List.getElem?_eq_getElem less)
    simp at read
  intro j low n row
  obtain ⟨a,xs,body,kind,read,mem⟩ := row
  have prior := List.getElem?_eq_getElem low
  cases Option.some.inj ((bodies _ _ prior).symm.trans body)
  have old := List.getElem?_eq_getElem (edges.entries _ (List.mem_of_getElem? prior)).2.1
  cases Option.some.inj ((rows _ _ old).symm.trans read)
  exact ⟨_,_,prior,kind,old,mem⟩

theorem marked {unit} (edit : Marked g h i unit) : RetainsOutputs g h := by
  obtain ⟨a,bodies,hit,rfl,set⟩ := edit
  constructor
  · change _ ≤ bodies.val.length
    rw [set,List.length_set]
  intro j _ n row
  obtain ⟨b,xs,body,kind,read,mem⟩ := row
  change bodies.val[j.val]? = some b at body
  rw [set] at body
  by_cases same : i.val = j.val
  · rw [←same,List.getElem?_set_self (List.getElem?_eq_some_iff.mp hit).choose] at body
    cases Option.some.inj body
    rw [same] at hit
    cases unit <;> exact ⟨a,xs,hit,kind,read,mem⟩
  rw [List.getElem?_set_ne same] at body
  exact ⟨b,xs,body,kind,read,mem⟩

theorem flags {ps} (edits : SourceImage.Flags g ps h) : RetainsOutputs g h := by
  induction edits with
  | none => exact ⟨le_rfl,fun _ _ _ row => row⟩
  | next edit _ ih => exact (marked edit).trans ih

theorem splice {node holder} (edit : Replacement g h node holder i) : RetainsOutputs g h := by
  cases holder <;> obtain ⟨_,_,_,rfl,_⟩ := edit <;> exact ⟨le_rfl,fun _ _ _ row => row⟩

end RetainsOutputs

end RustM4.SourceAdmission.SourceBranches
