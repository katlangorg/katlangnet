import Proofs.M4.ScanPush

namespace RustM4.Loading.ScanProof

open Aeneas.Std katlang_kernel modules.discover RustM2

variable {g : graph.Graph} {root : graph.Instance} {keyName : graph.Name}
    {x y : Scan} {i : graph.Instance} {c : modules.discover.Context}

theorem rows {r : graph.Rows} (ok : Good g root keyName x)
    (place : c.branch = none → ∀ v, g.rows.val[r.val]? = some v →
      ∀ n ∈ v.val, Outside g root (.term n))
    (run : Scan.rows x g r c = .ok y) : Good g root keyName y := by
  unfold Scan.rows at run
  obtain ⟨v,read,run⟩ := returned run
  have within : c.branch = none → ∀ n ∈ v.val, Outside g root (.term n) := by
    simp only [graph.Graph.bundle_items,fetch,deref_val,bind_ok] at read
    cases t : g.rows.val[r.val]? with
    | none => simp [t] at read
    | some list =>
      rw [t] at read
      cases Result.ok_injective read
      rw [deref_val]
      exact fun clear => place clear list t
  exact row_tasks within x _ y run ok

theorem sibling {d b}
    (next : modules.discover.Context.with c b = .ok d) : c.branch = d.branch := by
  simp [modules.discover.Context.with,modules.discover.Context.below,lift] at next
  subst d
  rfl

theorem body (ok : Good g root keyName x)
    (place : c.branch = none → Outside g root (.body i))
    (run : Scan.body x g i c = .ok y) : Good g root keyName y := by
  unfold Scan.body at run
  obtain ⟨a,get,run⟩ := returned run
  have stored := (Admit.body_iff ..).mp get
  obtain ⟨b,kind,run⟩ := returned run
  obtain ⟨s,edit,run⟩ := returned run
  obtain ⟨d,next,run⟩ := returned run
  have valid : Good g root keyName s := by
    cases b
    · have ordinary : a.kind ≠ .Family := fun eq => by rw [eq] at kind; cases Result.ok_injective kind
      rw [ite_eq_right Bool.false_ne_true] at edit
      obtain ⟨u,inner,edit⟩ := returned edit
      obtain ⟨w,outputs,properties⟩ := returned edit
      have since : c.branch = u.branch := by
        simp [modules.discover.Context.below,lift] at inner
        subst u
        rfl
      have seen := rows ok (fun clear _ read _ mem =>
        Outside.output (place (since.trans clear)) stored ordinary read mem) outputs
      rw [Scan.properties,get,bind_ok] at properties
      exact member_tasks (fun clear _ _ mem read =>
        Outside.property (place clear) stored ordinary mem read) _ _ _ properties seen
    rw [ite_eq_left rfl,Scan.clauses,get,bind_ok] at edit
    exact arm_tasks _ _ _ _ _ edit ok
  exact rows valid (fun clear _ read _ mem =>
    Outside.opened (place ((sibling next).trans clear)) stored read mem) run

end RustM4.Loading.ScanProof
