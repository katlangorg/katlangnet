import Proofs.M4.EagerScope
import Proofs.M4.CompletedIndex

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {s : scope.Scopes} {p : prelude.Prelude}
variable {a base math : graph.Algorithm} {root : graph.Instance}

def Guarded (bits : List Bool) (l : scope.Level) : Prop :=
  ∀ f k, l.ingress = some (.Arm f k) → bits[l.signature.val]? = some true

def Protected (s : scope.Scopes) : Prop := ∀ l ∈ s.levels.val, Guarded s.indexed.val l

theorem Protected.all (h : Protected s) : AllArms s :=
  fun _ l read => h l (List.mem_of_getElem? read)

private theorem updateOne {α : Type} {P : α → Prop} {vs : List α} {i : Nat} {b : α}
    (old : ∀ l ∈ vs, P l) (added : P b) : ∀ l ∈ vs.set i b, P l := by
  intro l mem
  obtain ⟨j,atJ⟩ := List.mem_iff_getElem?.mp mem
  by_cases same : i = j
  · subst j
    have inRange := (List.getElem?_eq_some_iff.mp atJ).choose
    simp at inRange
    simp [inRange] at atJ
    exact atJ ▸ added
  simp [same] at atJ
  exact old _ (List.mem_of_getElem? atJ)

theorem Protected.initial (h : Initial s g p base math) : Protected s := by
  obtain ⟨l,u,v,_,_,fresh,_,_,eq⟩ := h.levels
  unfold Protected
  rw [eq]
  apply updateOne
  · apply updateOne
    · intro a bound
      have : a = l := (List.mem_replicate.mp bound).2
      simp [Guarded,this,fresh]
    simp [Guarded]
  simp [Guarded]

theorem Protected.trace {xs t ts} (init : Protected s) (path : Prefix g p s xs t ts) :
    Protected t := by
  induction path with
  | refl => exact init
  | @next prior u _ _ _ _ ev old =>
    cases ev with
    | shared | present | last | child => exact old
    | occurrence _ _ here _ record =>
      obtain ⟨v,_,set⟩ := record.levels
      unfold Protected
      rw [set,record.index]
      have keep := old _ (List.mem_of_getElem? here)
      apply updateOne old
      exact keep
    | @openLevel e a l outer _ jobs slot _ reg =>
      obtain ⟨v,k,cs,_,_,set,_⟩ := reg.placed
      have before (m : scope.Level) (mem : m ∈ prior.levels.val) : Guarded u.indexed.val m := by
        intro f j arm
        rw [reg.signatures]
        have seen := old m mem f j arm
        simpa [flag,RustM3.write_val] using flag_before (s := prior) (j := m.signature) seen e.signature
      unfold Protected
      rw [set]
      apply updateOne
      · apply updateOne before
        intro _ _ _
        simp [layer,reg.signatures,slot.bound]
      exact before outer (List.mem_of_getElem? slot.ancestor)

end RustM4.Ownership
