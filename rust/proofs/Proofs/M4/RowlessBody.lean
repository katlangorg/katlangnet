import Proofs.M4.Rowless
import Proofs.M4.ScanBody
import Relations.M4.WrittenRows

namespace RustM4.SourceImage.NoLoads

open Aeneas.Std katlang_kernel modules.discover RustM2 Loading.ScanProof

variable {g : graph.Graph} {x y : Scan} {i : graph.Instance} {c : modules.discover.Context}

private theorem rows {r : graph.Rows} (zero : Ownership.containsRows g 0#usize [])
    (safe : Ready g x)
    (empty : ∀ b, c.branch = some b → Rowless g b.body → r = 0#usize)
    (run : Scan.rows x g r c = .ok y) : Ready g y := by
  rw [Scan.rows] at run
  obtain ⟨v,read,run⟩ := returned run
  refine row_frame (P := Ready g) ?_ _ _ _ run safe
  intro n mem s w ok push
  apply ok.add (x := .Row n c) _ push
  intro b hit blank
  have eq := empty b hit blank
  subst r
  obtain ⟨z,atZero,nothing⟩ := zero
  simp only [graph.Graph.bundle_items,fetch,deref_val,atZero,bind_ok] at read
  cases Result.ok_injective read
  simp [deref_val,nothing] at mem

theorem body (zero : Ownership.containsRows g 0#usize []) (safe : Ready g x)
    (inside : Valid g (.Body i c))
    (run : Scan.body x g i c = .ok y) : Ready g y := by
  rw [Scan.body] at run
  obtain ⟨a,get,run⟩ := returned run
  have stored := (Admit.body_iff ..).mp get
  have fields : ∀ w, c.branch = some w → Rowless g w.body →
      a.kind ≠ .Family ∧ a.opens = 0#usize ∧ a.output = 0#usize ∧
        ∀ (m : graph.Member) p, m ∈ a.properties.val → g.members.val[m.val]? = some p →
          Rowless g p.body := by
    intro w hit quiet
    cases inside w hit quiet with
    | make read kind opens output members =>
      cases Option.some.inj (read.symm.trans stored)
      exact ⟨kind,opens,output,members⟩
  obtain ⟨b,kind,run⟩ := returned run
  obtain ⟨s,edit,run⟩ := returned run
  obtain ⟨d,next,run⟩ := returned run
  have valid : Ready g s := by
    cases b
    · rw [ite_eq_right Bool.false_ne_true] at edit
      obtain ⟨u,inner,edit⟩ := returned edit
      obtain ⟨w,outputs,properties⟩ := returned edit
      have since : c.branch = u.branch := by
        simp [modules.discover.Context.below,lift] at inner
        subst u
        rfl
      have seen := rows zero safe (c := u) (fun q hit blank =>
        (fields q (since.trans hit) blank).2.2.1) outputs
      rw [Scan.properties,get,bind_ok] at properties
      refine member_frame (P := Ready g) ?_ _ _ _ properties seen
      intro m p mem read ctx same t z ok push
      exact ok.add (x := .Body p.body ctx)
        (fun q hit quiet => (fields q (same.trans hit) quiet).2.2.2 m p mem read) push
    rw [ite_eq_left rfl,Scan.clauses,get,bind_ok] at edit
    have family : a.kind = .Family := by
      cases h : a.kind <;> simp [h] at kind ⊢
    refine arm_frame (P := Ready g) c a.arms ?_ _ _ _ edit safe
    rintro id ctx ⟨q,branch,own⟩ t z ok push
    apply ok.add (x := .Body id ctx) _ push
    intro b hit blank
    cases Option.some.inj (hit.symm.trans branch)
    rcases own with rfl | far
    · exact blank
    exact ((fields _ far blank).1 family).elim
  exact rows zero valid (c := d) (fun q hit blank =>
    (fields q ((sibling next).trans hit) blank).2.1) run

end RustM4.SourceImage.NoLoads
