import Proofs.M4.ExpandedSize
import Proofs.M4.Crossings
import Proofs.M4.ParentQueue

/-! The declaration tour pays once for the completion of every distinct
handle and twice per outgoing position (inspection and entry). Count an
initial entry and a final empty inspection separately. -/

namespace RustM4.HostRules.Plain

open Aeneas.Std katlang_kernel Structural ParentGraph
open Admit.Walk (Table)
open scoped Classical

variable {g : graph.Graph} {d : Network} {root p : Part} {seen ps out : List Part}

/-- Outstanding occurrences fit in the entry and edges introduced so far. -/
def InFlow (d : Network) (root : Part) (seen ps : List Part) :=
  ∀ q : Part, (seen ++ ps).countP (fun a => decide (a = q)) ≤
    (root :: seen.flatMap (destinations d)).countP (fun a => decide (a = q))

theorem InFlow.first (d : Network) (root : Part) : InFlow d root [] [root] := by
  intro q
  simp

theorem InFlow.opened (h : InFlow d root seen (p::ps)) :
    InFlow d root (seen ++ [p]) (destinations d p ++ ps) := by
  intro q
  specialize h q
  simp only [List.flatMap_append,List.flatMap_singleton,List.countP_append,
    List.countP_cons,List.countP_nil] at h ⊢
  omega

theorem InFlow.dropped (h : InFlow d root seen (p::ps)) : InFlow d root seen ps := by
  intro q
  specialize h q
  simp only [List.countP_append,List.countP_cons] at h ⊢
  split at h <;> omega

theorem InFlow.multiple (h : InFlow d root seen (p::ps)) (old : p ∈ seen)
    (tail : Tour d seen ps out) (all : Tour d [] [root] out) : Multiple d root p := by
  refine ⟨out,all,?_⟩
  have monotone := Admit.Walk.new_positions tail p
  have prior : 0 < seen.countP (fun a => decide (a = p)) :=
    List.countP_pos_iff.mpr ⟨p,old,by simp⟩
  specialize h p
  simp [List.countP_cons] at h ⊢
  omega

def total (d : Network) (seen : List Part) :=
  seen.length + 2 * (seen.flatMap (destinations d)).length

theorem total_add (d : Network) (seen : List Part) (p : Part) :
    total d (seen ++ [p]) = total d seen + remaining d p 0#usize := by
  simp [total,destinations,remaining]
  omega

theorem total_le (walk : Tour d seen ps out) : total d seen ≤ total d out := by
  induction walk with
  | halt => exact Nat.le_refl _
  | skip _ _ ih => exact ih
  | enter _ _ ih =>
    rw [total_add] at ih
    omega

inductive Pending (d : Network) : List PendingPart → List Part → Nat → Prop where
  | nil : Pending d [] [] 0
  | more {xs ps n p k} : p ∈ d.nodes → simple p → Pending d xs ps n →
      Pending d (.more p k::xs) (pending d p k ++ ps) (n + remaining d p k)

inductive State (d : Network) : List PendingPart → List Part → Nat → Prop where
  | entering {xs ps n p} : p ∈ d.nodes → simple p → Pending d xs ps n →
      State d (.enter p::xs) (p::ps) (n+1)
  | scanning {xs ps n} : Pending d xs ps n → State d xs ps n

end RustM4.HostRules.Plain
