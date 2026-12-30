import Proofs.M4.HostSmallRows

/-! A small graph has a small reachable tour, even when the builder
has stored arbitrarily many empty rows. -/

namespace RustM4.HostRules.Small

open Aeneas.Std katlang_kernel RustM2 Structural ParentGraph
open Admit.Walk (Table Finishes Surveyed)
open Host.Storage (addresses covered)

-- Resolve the imported expression operators to ordinary arithmetic.
local infixl:65 (priority := high) " + " => HAdd.hAdd
local infixl:70 (priority := high) " * " => HMul.hMul

variable {g : graph.Graph} {d : Network} {root p q : Part} {s : admission.order.Order}
    {keep : graph.Instance → Bool} {i j : graph.Instance} {a : graph.Algorithm}
    {e : host.Entry} {xs : List Part} {path : Path} {f : Frame}

theorem reached (table : Table g d) (here : root ∈ d.nodes) (reach : Reached d root p) :
    p ∈ d.nodes := by
  induction reach with
  | here => exact here
  | next _ step ih =>
    obtain ⟨_,mem,rfl⟩ := List.mem_map.mp step
    exact table.closed _ ih _ mem

theorem listed (table : Table g d) (here : Admit.start e ∈ d.nodes)
    (reach : Reached d (Admit.start e) p) : p ∈ slots g := by
  have node := reached table here reach
  obtain ⟨diagram,layout,below⟩ := table.below
  obtain ⟨_,charge⟩ := layout.charges _ (below _ node).1 none
  have read := table.read _ node
  generalize d.children p = arcs at read
  cases read with
  | body get _ _ | level get _ _ _ | expr get _ | patterns get =>
    have inside := (List.getElem?_eq_some_iff.mp get).choose
    simp [slots]
    exact .inl ((Host.Storage.covered _ _).mpr inside)
  | head =>
    generalize diagram.weight _ = w at charge
    cases charge with
    | head get =>
      have inside := (List.getElem?_eq_some_iff.mp get).choose
      simp [slots]
      exact .inl ((Host.Storage.covered _ _).mpr inside)
  | @rows r _ b _ =>
    refine List.mem_append_right _ ?_
    generalize eq : preflight.Part.Rows r b = x at reach
    cases reach with
    | here => cases e <;> cases eq
    | next prior step =>
      rw [←eq] at step ⊢
      exact row (table.read _ (reached table here prior)) step

theorem length (small : Short g) (table : Table g d) (here : Admit.start e ∈ d.nodes)
    (tour : Tour d [] [Admit.start e] xs) (one : xs.Nodup) : xs.length ≤ 24 :=
  (one.length_le_of_subset (fun p mem => listed table here ((tour.exact p).mp mem))).trans
    (slot_length small)

end RustM4.HostRules.Small
