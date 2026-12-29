import Proofs.M4.FirstUse
import Proofs.M4.Reports

/-! Recover the visible prefix and overflow severity at the actual
diagnostic capacity. An uncertain use reserves neither a position in the
prefix nor a name in the index, even if the same name is reported later. -/

namespace RustM4.FirstUse

open Aeneas.Std katlang_kernel

def notice (id : graph.Instance) (x : Notice) : reports.Notice :=
  ⟨.Detection,x.site,.Detection (.Undeclared id x.key x.edge),.Error⟩

theorem count {g s f m id ns c seen xs z} (order : Order g s f m id ns c seen xs z) :
    xs.length ≤ ns.length := by
  induction order <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem recorded {early late cap} {r : reports.Reports}
    (stored : Reporting.Summary r early late cap) (id : graph.Instance)
    (z : «structure».gain.Gains) (xs : List Notice)
    (space : early.length + late.length + xs.length ≤ Usize.max) :
    ∃ out, replay id z xs r = .ok (out,z) ∧
      Reporting.Summary out early (late ++ xs.map (notice id)) cap := by
  induction xs generalizing late r with
  | nil => exact ⟨r,rfl,by simpa using stored⟩
  | cons x xs ih =>
    simp only [List.length_cons] at space
    obtain ⟨t,put,all⟩ := Reporting.record r early late cap (notice id x) stored (by omega)
    obtain ⟨u,run,ok⟩ := ih all (by simp; omega)
    change reports.Reports.error r .Detection x.site (.Detection (.Undeclared id x.key x.edge)) =
      .ok t at put
    exact ⟨u,by rw [replay,put,bind_ok,run],by simpa using ok⟩

/-- All input capacities, including zero and an already truncated
syntax prefix. The bound is on the total counter, independently of the
number of available display positions. -/
theorem reported {g s f m id prior c r z early late cap}
    (before : Reporting.Summary prior early late cap)
    (call : reports.detection.closed g s f m id prior c = .ok (r,z))
    (space : ∀ row, f.summaries.val[id.val]? = some row →
      early.length + late.length + row.detected.val.length ≤ Usize.max) :
    ∃ row xs, f.summaries.val[id.val]? = some row ∧
      Order g s f m id row.detected.val c [] xs z ∧
      (xs.map (·.key)).Nodup ∧ Reporting.Summary r early (late ++ xs.map (notice id)) cap ∧
      r.errors.val = prior.errors.val + xs.length ∧
      r.count.val = prior.count.val + xs.length := by
  obtain ⟨row,xs,get,order,once,run⟩ := history call
  obtain ⟨u,actual,summary⟩ := recorded before id z xs (by
    have := space row get
    have := count order
    omega)
  cases Result.ok_injective (actual.symm.trans run)
  refine ⟨row,xs,get,order,once,summary,?_,?_⟩
  · have all : (xs.map (notice id)).countP Reporting.error = xs.length := by
      suffices h : ∀ ys : List Notice, (ys.map (notice id)).countP Reporting.error = ys.length from h xs
      intro ys
      induction ys with
      | nil => rfl
      | cons x ys ih => simp [List.countP_cons,Reporting.error,notice,ih]
    rw [summary.errors,before.errors,List.countP_append,all,Nat.add_assoc]
  simp [before.total,summary.total,Nat.add_assoc]

end RustM4.FirstUse
