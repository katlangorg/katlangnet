import Proofs.M4.ScopeCensus

/-! No cleanliness or tree-shape assumption. A repeated address
does not consume another slot, and only the owning list grows. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {p : prelude.Prelude} {s t : scope.Scopes}
  {base math a : graph.Algorithm} {l outer : scope.Level} {e : scope.Entry}
  {ts jobs : Jobs}

theorem Census.attach {n : graph.Node} {r : scope.Occurrence} (prior : Census g s)
    (openSite : s.sites.val[n.val]? = some none) (here : s.levels.val[r.owner.val]? = some l)
    (record : Attached s n r l t) : Census g t := by
  obtain ⟨v,more,set⟩ := record.levels
  have list := change_total occurrences here {l with occurrences := v}
  have site := change_total absent openSite (some r)
  have size := change_total descendants here {l with occurrences := v}
  have count := change_total unassigned here {l with occurrences := v}
  refine ⟨by simp [set,prior.levels],by simp [record.sites,prior.sites],
    by rw [record.index,prior.indexed],?_,?_,?_,?_,
    by rw [record.regions,record.order];exact prior.deferred,
    by rw [record.unused,record.order];exact prior.unused⟩
  · rw [set]
    exact all_set prior.empty _ (prior.empty l (List.mem_of_getElem? here))
  · have := prior.visits
    rw [set,record.sites]
    simp only [absent,Option.isNone_none,Option.isNone_some,↓reduceIte,Bool.false_eq_true] at site
    rw [show occurrences {l with occurrences := v} = occurrences l + 1 by
      simp [occurrences,more]] at list
    omega
  · rw [set,record.order,←prior.edges]
    exact Nat.add_right_cancel size
  rw [set,record.order,Nat.add_right_cancel count]
  exact prior.entered

theorem Census.enroll (prior : Census g s) (slot : Fresh g s e a l outer ts)
    (registered : Enrolled g p s e a l outer t jobs) : Census g t := by
  obtain ⟨v,k,cs,_,longer,set,_⟩ := registered.placed
  let first := layer l e a p v k s.earlier outer t.order
  let parent := {outer with children := cs}
  have distinct : e.body.val ≠ (container s e).val := fun h =>
    slot.separate (UScalar.eq_of_val_eq h)
  have here : (s.levels.val.set e.body.val first)[(container s e).val]? = some outer := by
    simp [distinct,slot.ancestor]
  refine ⟨by simp [set,prior.levels],by rw [registered.sites,prior.sites],
    by simp [registered.signatures,prior.indexed],?_,?_,?_,?_,?_,?_⟩
  · rw [set]
    exact all_set (all_set prior.empty _ (by simp [layer])) _
      (prior.empty outer (List.mem_of_getElem? slot.ancestor))
  · have one := change_total occurrences slot.level first
    have two := change_total occurrences here parent
    rw [set,registered.sites,Nat.add_right_cancel two,Nat.add_right_cancel one]
    exact prior.visits
  · have one := change_total descendants slot.level first
    have two := change_total descendants here parent
    rw [show descendants parent = descendants outer + 1 by
      simp [descendants,parent,longer],Nat.add_right_cancel one] at two
    rw [set,registered.order,List.length_append,←prior.edges]
    rw [Nat.add_comm (descendants outer) 1,←Nat.add_assoc] at two
    exact Nat.add_right_cancel two
  · have one := change_total unassigned slot.level first
    have two := change_total unassigned here parent
    rw [set,registered.order,List.length_append,List.length_singleton,Nat.add_right_cancel two]
    have := prior.entered
    rw [show unassigned l = 1 by simp [unassigned,slot.unset],
      show unassigned first = 0 by simp [unassigned,first,layer]] at one
    omega
  · have := prior.deferred
    rw [registered.regions,registered.order]
    split <;> simp only [List.length_append,List.length_singleton] <;> omega
  have := prior.unused
  rw [registered.unused,registered.order]
  split <;> simp only [List.length_append,List.length_singleton] <;> omega

theorem Prefix.census {xs ys} (path : Prefix g p s xs t ys) (start : Census g s) :
    Census g t := by
  induction path with
  | refl => exact start
  | next _ step ih =>
    cases step with
    | shared | present | last | child => exact ih
    | occurrence _ vacant here _ record => exact ih.attach vacant here record
    | openLevel slot _ registered => exact ih.enroll slot registered

end RustM4.Ownership
