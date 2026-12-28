import Proofs.M4.PlainLookup

namespace RustM4.HostRules.Short

open Aeneas.Std katlang_kernel RustM2 Structural ParentGraph
open Admit.Walk (Table Surveyed)

def task : PendingPart → Job
  | .enter p => .Enter ⟨p,0#usize,none,0#usize⟩
  | .more p j => .More ⟨p,0#usize,none,j⟩

def handle : PendingPart → Part
  | .enter p | .more p _ => p

def frames : List PendingPart → Nat
  | [] => 0
  | .enter _::xs => xs.length
  | .more .. ::xs => xs.length + 1

structure Width (d : Network) (seen : List Part) (xs : List PendingPart) : Prop where
  once : seen.Nodup
  inside : seen ⊆ d.nodes
  valid : ∀ x ∈ xs, handle x ∈ d.nodes
  depth : frames xs ≤ seen.length

variable {g : graph.Graph} {d : Network} {p : Part} {j k : Usize} {e : Arc}
  {seen : List Part} {xs : List PendingPart} {x : PendingPart}

theorem Width.room (table : Table g d) (h : Width d seen (x::xs)) : xs.length + 2 ≤ Usize.max := by
  have cap := table.space.parts
  have size := h.once.length_le_of_subset h.inside
  have dep := h.depth
  cases x <;> simp only [frames] at dep <;> omega

theorem Width.tail (h : Width d seen (x::xs)) : Width d seen xs := by
  refine ⟨h.once,h.inside,fun y mem => h.valid _ (List.mem_cons_of_mem _ mem),?_⟩
  have dep := h.depth
  have le : frames xs ≤ xs.length := by
    cases xs with
    | nil => exact Nat.le_refl _
    | cons a rest => cases a <;> simp [frames]
  cases x <;> simp only [frames] at dep <;> omega

theorem Width.fresh (h : Width d seen (.enter p::xs)) (new : p ∉ seen) :
    Width d (seen ++ [p]) (.more p 0#usize::xs) := by
  have here : p ∈ d.nodes := h.valid _ List.mem_cons_self
  refine ⟨?_,?_,?_,?_⟩
  · rw [List.nodup_append]
    refine ⟨h.once,by simp,?_⟩
    intro q mem other one eq
    exact new (by rwa [← (eq.trans (List.mem_singleton.mp one))])
  · intro a mem
    rw [List.mem_append,List.mem_singleton] at mem
    rcases mem with mem|rfl
    · exact h.inside mem
    exact here
  · intro y mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact here
    exact h.tail.valid _ mem
  simpa [frames] using h.depth

theorem Width.descend (table : Table g d) (h : Width d seen (.more p j::xs))
    (edge : (d.children p)[j.val]? = some e) :
    Width d seen (.enter e.part::.more p k::xs) := by
  have here : p ∈ d.nodes := h.valid _ List.mem_cons_self
  refine ⟨h.once,h.inside,?_,h.depth⟩
  intro y mem
  simp only [List.mem_cons] at mem
  rcases mem with rfl|rfl|mem
  · exact table.closed _ here _ (List.mem_of_getElem? edge)
  · exact here
  exact h.tail.valid _ mem

end RustM4.HostRules.Short
