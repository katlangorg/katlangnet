import Proofs.M4.ParentMore

namespace RustM4.ParentGraph

open Aeneas.Std katlang_kernel Structural Ownership

variable {g : graph.Graph} {d : Network} {p : Part} {seen : List Part}

def pending (d : Network) (p : Part) (k : Usize) :=
  ((d.children p).drop k.val).map (·.part)

def remaining (d : Network) (p : Part) (k : Usize) :=
  2 * ((d.children p).length - k.val) + 1

/-- Only the top frame may be an Enter. Every More below it belongs
to a distinct registered ancestor. -/
inductive Agenda (d : Network) : List Task → List Part → Nat → Prop where
  | nil : Agenda d [] [] 0
  | more {xs ps n p k} : p ∈ d.nodes → Agenda d xs ps n →
    Agenda d (.More p k::xs) (pending d p k ++ ps) (n + remaining d p k)

inductive State (d : Network) (seen : List Part) : List Task → List Part → Nat → Prop where
  | inspect {xs ps n} : Agenda d xs ps n → xs.length ≤ seen.length →
    State d seen xs ps n
  | enter {xs ps n p} : p ∈ d.nodes → Agenda d xs ps n → xs.length ≤ seen.length →
    State d seen (.Enter p :: xs) (p::ps) (n+1)

def rank (d : Network) (seen : List Part) (n : Nat) :=
  (d.nodes.length - seen.length) * (2 * Usize.max + 2) + n

theorem decrease_bound (bound : ∀ x ∈ d.nodes, (d.children x).length ≤ Usize.max) {i : Marks} {n}
    (mem : p ∈ d.nodes) (t : Tracked d i (seen ++ [p])) :
    rank d (seen ++ [p]) (n + remaining d p 0#usize) < rank d seen (n+1) := by
  have size := t.bound
  simp only [List.length_append,List.length_singleton] at size
  have step : d.nodes.length - seen.length = d.nodes.length - (seen.length + 1) + 1 := by omega
  have := bound _ mem
  simp [rank,remaining,step,Nat.add_mul]
  omega

theorem decrease (spec : Describes g d) {i : Marks} {n}
    (mem : p ∈ d.nodes) (t : Tracked d i (seen ++ [p])) :
    rank d (seen ++ [p]) (n + remaining d p 0#usize) < rank d seen (n+1) :=
  decrease_bound spec.bounded mem t

end RustM4.ParentGraph
