import Proofs.M4.HostSmallSlots

/-! The two possible contexts suffice after the region cut as well.
The heads relevant to any part occur among actual name reads. -/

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


def keys (xs : List Part) (y : Path) : List ContextKey :=
  xs.map (fun p => (p,[])) ++ xs.map (fun p => (p,y))

theorem keys_count (y : Path) : (keys xs y).length = xs.length * 2 := by
  simp [keys,Nat.mul_two]

theorem keys_parts {y : Path} {k : ContextKey} (mem : k ∈ keys xs y) : k.1 ∈ xs := by
  rcases List.mem_append.mp mem with left|right
  · obtain ⟨_,inxs,rfl⟩ := List.mem_map.mp left
    exact inxs
  obtain ⟨_,inxs,rfl⟩ := List.mem_map.mp right
  exact inxs

theorem cut {y : Path} (reads : graph.Name → Prop) (short : y.length ≤ 1) (mem : p ∈ xs)
    (position : path = [] ∨ path = y) :
    ∃ tail, Regions.Cut g reads path tail ∧ (p,tail) ∈ keys xs y := by
  have empty : (p,[]) ∈ keys xs y := List.mem_append_left _ (List.mem_map.mpr ⟨p,mem,rfl⟩)
  rcases position with gone|same
  · subst path; exact ⟨[],.empty,empty⟩
  subst y
  cases path with
  | nil => exact ⟨[],.empty,empty⟩
  | cons i ps =>
    have zero : ps = [] := List.length_eq_zero_iff.mp (by simpa using short)
    subst ps
    by_cases found : ∃ n, reads n ∧ declared g i n ≠ none
    · obtain ⟨n,read,hit⟩ := found
      exact ⟨_,.keep read hit,List.mem_append_right _ (List.mem_map.mpr ⟨p,mem,rfl⟩)⟩
    exact ⟨[],.drop (fun n read => Classical.byContradiction fun ne => found ⟨n,read,ne⟩) .empty,empty⟩

def names (g : graph.Graph) : List graph.Name :=
  g.nodes.val.filterMap fun e => match e.term with
    | .Read n => some n
    | _ => none

theorem names_count (small : Short g) : (names g).length ≤ 4 := by
  have := (units small).1
  exact (List.length_filterMap_le _ _).trans (show g.nodes.val.length ≤ 4 by omega)

theorem heads {n} (hit : Regions.FromAlias g n p) : n ∈ names g := by
  obtain ⟨_,_,_,_,⟨_,_,e,_,get,read⟩,_⟩ := hit
  exact List.mem_filterMap.mpr ⟨e,List.mem_of_getElem? get,by simp [read]⟩

end RustM4.HostRules.Small
