import Proofs.M4.SourceComparisonScan
import Proofs.M4.SourceScanZone

/-! Selection clears one pending flag in the submitted copy. The full
preflight graph already inspected that body's children. Its charges,
depth evidence and addresses are unchanged. Only the later filtering
of the declaration walk sees a different flag. -/

namespace RustM4.Clauses.Revealed

open Aeneas.Std katlang_kernel Structural Host.Storage SourceAdmission

variable {g : graph.Graph} {i j : graph.Instance} {a b : graph.Algorithm}
  {p : Part} {es : List Arc} {d : Diagram}

private theorem lookup (atI : g.bodies.val[i.val]? = some a)
    (read : g.bodies.val[j.val]? = some b) :
    ∃ v, (shown g i a).bodies.val[j.val]? = some {b with pending := v} := by
  by_cases eq : i.val = j.val
  · rw [← eq] at read ⊢
    cases Option.some.inj (atI.symm.trans read)
    exact ⟨false,by simp [shown,RustM3.write_val,
      List.getElem?_set_self (List.getElem?_eq_some_iff.mp atI).choose]⟩
  exact ⟨b.pending,by simp [shown,RustM3.write_val,List.getElem?_set_ne eq,read]⟩

private theorem property (atI : g.bodies.val[i.val]? = some a)
    (k e) (edge : memberEdge g k e) : memberEdge (shown g i a) k e := by
  obtain ⟨m,b,member,read,rfl⟩ := edge
  obtain ⟨_,get⟩ := lookup atI read
  exact ⟨m,_,member,get,rfl⟩

private theorem fields (atI : g.bodies.val[i.val]? = some a)
    (read : Children g false p es) : Children (shown g i a) false p es := by
  cases read with
  | body hit props bound =>
    obtain ⟨_,get⟩ := lookup atI hit
    have out := Children.body (last := false) get (props.imp (property atI)) bound
    exact out
  | level level hit props bound =>
    obtain ⟨_,get⟩ := lookup atI hit
    have out := Children.level (g := shown g i a) (last := false) level get
      (props.imp (property atI)) bound
    exact out
  | @expr n e xs node read =>
    refine .expr node ?_
    cases k : e.term <;> rw [k] at read <;> exact read
  | rows read => exact .rows read
  | patterns read => exact .patterns read
  | head => exact .head

theorem layout (atI : g.bodies.val[i.val]? = some a)
    (plan : Layout g .Evaluation d) : Layout (shown g i a) .Evaluation d := by
  refine ⟨plan.capacity,plan.bounded,fun p h => fields atI (plan.arcs p h),plan.closed,?_,?_⟩
  · intro p h site
    obtain ⟨nearest,cost⟩ := plan.charges p h site
    refine ⟨nearest,?_⟩
    generalize d.weight p = height at cost ⊢
    cases cost with
    | body => exact .body
    | level => exact .level
    | rows => exact .rows
    | expr read => exact .expr read
    | head read => exact .head read
    | patterns read => exact .patterns read
  intro p h e hit
  rw [plan.bridges p h e hit]
  simp [bridge,spine,expansion,populated,shown]

theorem local_slots {root : Part} (atI : g.bodies.val[i.val]? = some a)
    (locality : Scan.Local g d root) : Scan.Local (shown g i a) d root := by
  intro j seen b hit
  have valid := (List.getElem?_eq_some_iff.mp hit).choose
  simp only [shown,RustM3.write_val,List.length_set] at valid
  have old := List.getElem?_eq_getElem valid
  obtain ⟨_,get⟩ := lookup atI old
  cases Option.some.inj (get.symm.trans hit)
  have slots := locality j seen _ old
  exact slots

end RustM4.Clauses.Revealed
