import Proofs.M4.RootCall
import Proofs.M4.EmptyNetwork

/-! Address safety of collected edges. Slots in a body always have a
reader. A successful place lookup supplies three further reader slots
in the same table. Appending a slot does not invalidate either class. -/

namespace RustM4.Access

open Aeneas.Std katlang_kernel RustM2

structure Links (f : Flow) : Prop where
  filters : ∀ i : Slot, ∀ p, f.sets.val[i.val]? = some p → ValidFilter f.levels p.filter
  readers : ∀ i : Slot, ∀ p, f.sets.val[i.val]? = some p →
    ∀ j ∈ p.readers.val, j.val < f.sets.val.length

namespace Ports

abbrev Inside (f : Flow) (k : Slot) := k.val < f.sets.val.length

def Located (f : Flow) (w : Places) :=
  Inside f w.consult ∧ Inside f w.crossed ∧ Inside f w.opened

structure Safe (g : graph.Graph) (f : Flow) : Prop extends Links f where
  floor : g.bodies.val.length ≤ f.sets.val.length
  length : f.levels.links.val.length = g.bodies.val.length
  places : ∀ i : graph.Instance, ∀ w, f.places.val[i.val]? = some w → Located f w

variable {g : graph.Graph} {x y z : Flow} {i k : Slot} {p q : Port}

theorem planned (plan : Planned g.bodies.val.length x)
    (len : x.levels.links.val.length = g.bodies.val.length) : Safe g x := by
  have clean (i : Slot) (p : Port) (read : x.sets.val[i.val]? = some p) :=
    plan.every len p (List.mem_of_getElem? read)
  refine ⟨⟨fun i p h => (clean i p h).2,?_⟩,?_,len,?_⟩
  · intro j r atJ k inside
    simp [(clean j r atJ).1.2] at inside
  · obtain ⟨ps,qs,eq,left,_⟩ := plan
    simp [eq,left.1]
  · intro j w lookup
    obtain ⟨ps,qs,eq,left,count,size,other⟩ := plan
    have lt := (List.getElem?_eq_some_iff.mp lookup).choose
    obtain ⟨_,u,_,_,_,_,read,a,b,c,_⟩ := other j.val (lt.trans_eq size)
    cases Option.some.inj (read.symm.trans lookup)
    simp only [Located,Inside,eq,List.length_append,left.1,count]
    omega

theorem place (h : Safe g x) {w : Places} (run : exposure.Flow.place x i = .ok w) :
    Located x w := by
  cases read : x.places.val[i.val]? with
  | none => simp [exposure.Flow.place,fetch,read] at run
  | some v =>
    simp [exposure.Flow.place,fetch,read] at run
    exact h.places i w (by rw [read,run])

/-- An operation may change other fields of the flow, including its
meter and need index. Only the extent of the reader table can grow. -/
structure Progress (g : graph.Graph) (x y : Flow) : Prop where
  size : x.sets.val.length ≤ y.sets.val.length
  safe : Safe g y

theorem Progress.thenDo (h : Progress g x y) (k : Progress g y z) : Progress g x z :=
  ⟨h.size.trans k.size,k.safe⟩

theorem Progress.keep (h : Progress g x y) (v : Inside x k) : Inside y k :=
  lt_of_lt_of_le v h.size

theorem same (h : Safe g x) (ports : y.sets = x.sets)
    (links : y.levels = x.levels) (loc : y.places = x.places) : Progress g x y := by
  refine ⟨by rw [ports],⟨⟨?_,?_⟩,by rw [ports];exact h.floor,by rw [links];exact h.length,?_⟩⟩
  · rw [ports,links]
    exact h.filters
  · rw [ports]
    exact h.readers
  · simp only [loc,Located,Inside,ports]
    exact h.places

theorem change (h : Safe g x) (links : y.levels = x.levels) (loc : y.places = x.places)
    (size : x.sets.val.length ≤ y.sets.val.length)
    (every : ∀ j : Slot, ∀ r, y.sets.val[j.val]? = some r →
      ValidFilter x.levels r.filter ∧ ∀ a ∈ r.readers.val, Inside x a) : Progress g x y := by
  refine ⟨size,⟨⟨?_,?_⟩,h.floor.trans size,by rw [links];exact h.length,?_⟩⟩
  · intro j r read
    rw [links]
    exact (every j r read).1
  · intro j r read a mem
    exact lt_of_lt_of_le ((every j r read).2 a mem) size
  · intro j w atJ
    rw [loc] at atJ
    obtain ⟨a,b,c⟩ := h.places j w atJ
    exact ⟨lt_of_lt_of_le a size,lt_of_lt_of_le b size,lt_of_lt_of_le c size⟩

theorem update (h : Safe g x) (read : x.sets.val[i.val]? = some p)
    (eq : q.filter = p.filter) (valid : ∀ a ∈ q.readers.val, Inside x a) :
    Progress g x {x with sets := RustM3.write x.sets i q} := by
  refine change h rfl rfl (by simp [RustM3.write_val]) ?_
  intro j r lookup
  by_cases same : i = j
  · subst j
    have lt := (List.getElem?_eq_some_iff.mp read).choose
    simp [RustM3.write_val,lt] at lookup
    subst r
    exact ⟨by rw [eq]; exact h.filters i p read,valid⟩
  have ne : i.val ≠ j.val := fun e => same (UScalar.eq_of_val_eq e)
  simp [RustM3.write_val,ne] at lookup
  exact ⟨h.filters j r lookup,h.readers j r lookup⟩

theorem allocate (h : Safe g x) {filter : exposure.Filter} (good : ValidFilter x.levels filter)
    (run : exposure.Flow.slot x filter = .ok (k,y)) : Progress g x y ∧ Inside y k := by
  unfold exposure.Flow.slot at run
  obtain ⟨v,push,eq⟩ := returned run
  cases Result.ok_injective eq
  have add := Root.appended push
  refine ⟨?_,by simp [Inside,add]⟩
  refine change h rfl rfl (by simp [add]) ?_
  intro j r lookup
  by_cases lt : j.val < x.sets.val.length
  · simp only [add,List.getElem?_append_left lt] at lookup
    exact ⟨h.filters j r lookup,h.readers j r lookup⟩
  have bound := (List.getElem?_eq_some_iff.mp lookup).choose
  simp only [add,List.length_append,List.length_cons,List.length_nil] at bound
  have last : j.val = x.sets.val.length := by omega
  simp [add,last] at lookup
  subst r
  exact ⟨good,by simp⟩

end Ports
end RustM4.Access
