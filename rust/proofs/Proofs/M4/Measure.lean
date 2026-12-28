import Proofs.M4.RoundTrip

namespace RustM4.Access.Judgment

open Aeneas.Std katlang_kernel KatLang
open scoped Classical

variable {m : Model} {ctx : NSD.Reader} {shape : Expr → Prop} {e : Expr}
variable {a b : Facts} {i : Slot} {n : Need}

/-- Count positions, without any requirement that the enclosing
prelude or the syntax used distinct binder spellings. -/
def positions (m : Model) : List Job :=
  m.publicSlots.flatMap fun x => m.binders.map (fun n => (x.id,n))

theorem card (m : Model) : (positions m).length = m.publicSlots.length * m.binders.length := by
  unfold positions
  induction m.publicSlots with
  | nil => simp
  | cons a xs ih => simp [ih,Nat.add_mul,Nat.add_comm]

noncomputable def cost (prior : Facts) : List Job → Nat
  | [] => 0
  | (i,n)::xs => if prior i n then cost prior xs else cost prior xs + 1

theorem upper (a : Facts) (xs : List Job) : cost a xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    cases x
    rw [cost,List.length_cons]
    split <;> omega

theorem smaller (h : Included a b) (xs : List Job) : cost b xs ≤ cost a xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    obtain ⟨j,r⟩ := x
    rw [cost,cost]
    by_cases prior : a j r
    · simp [prior,h _ _ prior,ih]
    simp only [prior,ite_false]
    split <;> omega

theorem progress (h : Included a b) {xs : List Job} (inside : (i,n) ∈ xs)
    (fresh : ¬ a i n) (now : b i n) : cost b xs < cost a xs := by
  induction xs with
  | nil => cases inside
  | cons x xs ih =>
    obtain ⟨j,r⟩ := x
    rcases List.mem_cons.mp inside with eq|tail
    · cases eq
      have := smaller h xs
      simp only [cost,fresh,now,ite_false,ite_true]
      omega
    have := ih tail
    by_cases prior : a j r
    · simp [cost,prior,h _ _ prior,this]
    simp only [cost,prior,ite_false]
    split <;> omega

theorem decreases (law : Local m ctx shape)
    (seed : ∀ i n, Holds m.network.ports i n → n ∈ m.binders)
    (tree : shape e) (h : Increasing m e)
    (change : (memberExposures (installed ctx e).1 == memberExposures e) ≠ true) :
    cost (reported m (installed ctx e).1) (positions m) < cost (reported m e) (positions m) := by
  have keep : Included (reported m e) (reported m (installed ctx e).1) :=
    fun i n r => (law.reads e tree i n).mpr (h.grows i n r)
  by_contra stuck
  apply change
  apply law.canonical e tree
  intro i n next
  by_contra notYet
  have reached := (Increasing.step law tree h).valid i n next
  have bound := inDomain (m := m) seed reached
  have member : (i,n) ∈ positions m := by
    obtain ⟨⟨x,k⟩,mem,addr,_⟩ := next
    have found : m.publicSlots[k]? = some x := List.mem_zipIdx_iff_getElem?.mp mem
    exact List.mem_flatMap.mpr ⟨x,List.mem_of_getElem? found,List.mem_map.mpr ⟨n,bound,by rw [←addr]⟩⟩
  exact stuck (progress keep member notYet next)

end RustM4.Access.Judgment
