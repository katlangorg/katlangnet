import Proofs.M4.FlagReserve

/-! A member task names a property listed on the allocating body.
An arm task retains the family address even though its lexical
parent is the parent of the family. -/

namespace RustM4.FixedMiss

open Aeneas.Std katlang_kernel Ownership SourceImage.PropertyOwners

variable {g : graph.Graph} {p : prelude.Prelude}

def PendingRoute (g : graph.Graph) : scope.Task → Prop
  | .Enter e => Routed g (some e.ingress)
  | _ => True

theorem scheduled_routes (listed : Listed g) {e : scope.Entry} {a work rows}
    (get : g.bodies.val[e.body.val]? = some a) (picked : adopted g e rows a work) :
    ∀ task ∈ work, PendingRoute g task := by
  intro task mem
  have inside := (List.getElem?_eq_some_iff.mp get).choose
  unfold adopted at picked
  split at picked
  · obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp mem
    have low := (List.getElem?_eq_some_iff.mp atI).choose
    rw [picked.1] at low
    have high := lt_of_lt_of_le low a.arms.property
    let j := Usize.ofNatCore i (by simp [Usize.max,Usize.numBits] at high ⊢; omega)
    have read := picked.2 j _ (List.getElem?_eq_getElem low)
    cases Option.some.inj (read.symm.trans atI)
    exact inside
  obtain ⟨_,_,rfl⟩ := picked
  simp only [orderTasks,List.mem_append] at mem
  rcases mem with (opened | property) | out
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp opened
    exact trivial
  · obtain ⟨m,hit,call⟩ := List.mem_filterMap.mp property
    obtain ⟨b,read,owns⟩ := listed.2 e.body a get m hit
    unfold propertyTask at call
    obtain ⟨_,_,call⟩ := Option.bind_eq_some_iff.mp call
    obtain ⟨_,_,call⟩ := Option.bind_eq_some_iff.mp call
    split at call
    · contradiction
    cases Option.some.inj call
    exact ⟨b,read,by rw [owns]; exact inside⟩
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp out
  exact trivial

theorem continued_route {n r term next} (step : continues g p n r term = some next) :
    PendingRoute g next := by
  unfold continues at step
  split at step
  · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp step
    unfold below
    split <;> exact trivial
  cases Option.some.inj step
  exact trivial

end RustM4.FixedMiss
