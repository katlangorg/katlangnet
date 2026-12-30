import Proofs.M4.HostReach

namespace RustM4.Host.Storage

open Aeneas.Std katlang_kernel Structural RustM2

variable {g : graph.Graph} {p : Part} {n : Nat}

theorem Traversable.declarations (t : Traversable g n) (ids : List graph.Member)
    (bound : ∀ i ∈ ids, i.val < g.members.val.length) :
    ∃ ms, List.Forall₂ (memberEdge g) ids ms ∧ ∀ e ∈ ms, InRange g e.part := by
  induction ids with
  | nil => exact ⟨[],.nil,by simp⟩
  | cons i ids ih =>
    have get := List.getElem?_eq_getElem (bound i List.mem_cons_self)
    have inside := (t.members _ (List.mem_of_getElem? get)).trans_le t.bodies
    have read := List.getElem?_eq_getElem inside
    obtain ⟨ms,linked,safe⟩ := ih (fun j h => bound j (.tail _ h))
    refine ⟨_::ms,.cons ⟨_,_,get,read,rfl⟩ linked,?_⟩
    intro e mem
    rcases List.mem_cons.mp mem with rfl|prior
    · exact inside
    exact safe _ prior

theorem Addressed.declarations (t : Addressed g n) (ids : List graph.Member)
    (bound : ∀ i ∈ ids, i.val < g.members.val.length) :
    ∃ ms, List.Forall₂ (memberEdge g) ids ms ∧ ∀ e ∈ ms, InRange g e.part :=
  t.traversable.declarations ids bound

theorem declarations (t : Tables g n) (ids : List graph.Member)
    (bound : ∀ i ∈ ids, i.val < g.members.val.length) :
    ∃ ms, List.Forall₂ (memberEdge g) ids ms ∧ ∀ e ∈ ms, InRange g e.part :=
  t.addressed.declarations ids bound

theorem arm_length (xs : List graph.Arm) : (arms xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    unfold arms at ih ⊢
    simp [ih]
    omega

theorem small_payload (a : graph.Algorithm) : (payload a).length ≤ 2 * a.arms.val.length + 2 := by
  cases kind : a.kind <;> simp [payload,kind,arm_length]

theorem Traversable.arm_inside (t : Traversable g n) {xs : List graph.Arm}
    (ok : ∀ a ∈ xs, a.body.val < n ∧ a.patterns.val < g.patterns.val.length) :
    ∀ e ∈ arms xs, InRange g e.part := by
  intro e mem
  obtain ⟨a,ma,edge⟩ := List.mem_flatMap.mp mem
  obtain ⟨body,ps⟩ := ok a ma
  simp at edge
  rcases edge with rfl|rfl
  · exact ps
  exact body.trans_le t.bodies

theorem Addressed.arm_inside (t : Addressed g n) {xs : List graph.Arm}
    (ok : ∀ a ∈ xs, a.body.val < n ∧ a.patterns.val < g.patterns.val.length) :
    ∀ e ∈ arms xs, InRange g e.part :=
  t.traversable.arm_inside ok

theorem arm_inside (t : Tables g n) {xs : List graph.Arm}
    (ok : ∀ a ∈ xs, a.body.val < n ∧ a.patterns.val < g.patterns.val.length) :
    ∀ e ∈ arms xs, InRange g e.part :=
  t.addressed.arm_inside ok

theorem Traversable.payload_inside (t : Traversable g n) {a : graph.Algorithm}
    (mem : a ∈ g.bodies.val) : ∀ e ∈ payload a, InRange g e.part := by
  obtain ⟨_,output,parameters,_,target,all⟩ := t.entries a mem
  cases kind : a.kind
  case Family => simpa [payload,kind] using t.arm_inside all
  case Alias =>
    simp [kind] at target
    simp [kind,payload,rowEdge,bare,InRange,target]
  all_goals simp [payload,kind,bare,InRange,output,parameters]

theorem Addressed.payload_inside (t : Addressed g n) {a : graph.Algorithm}
    (mem : a ∈ g.bodies.val) : ∀ e ∈ payload a, InRange g e.part :=
  t.traversable.payload_inside mem

theorem payload_inside (t : Tables g n) {a : graph.Algorithm}
    (mem : a ∈ g.bodies.val) : ∀ e ∈ payload a, InRange g e.part :=
  t.addressed.payload_inside mem

theorem Traversable.parent_inside (t : Traversable g n) {a : graph.Algorithm}
    (mem : a ∈ g.bodies.val) :
    (parents a).length ≤ 1 ∧ ∀ e ∈ parents a, InRange g e.part := by
  have ok := (t.entries a mem).2.2.2.1
  cases h : a.parent <;> simp [h,parents,bare,InRange] at ok ⊢
  exact ok

theorem Addressed.parent_inside (t : Addressed g n) {a : graph.Algorithm}
    (mem : a ∈ g.bodies.val) :
    (parents a).length ≤ 1 ∧ ∀ e ∈ parents a, InRange g e.part :=
  t.traversable.parent_inside mem

theorem parent_inside (t : Tables g n) {a : graph.Algorithm}
    (mem : a ∈ g.bodies.val) :
    (parents a).length ≤ 1 ∧ ∀ e ∈ parents a, InRange g e.part :=
  t.addressed.parent_inside mem

end RustM4.Host.Storage
