import Proofs.M4.HostDecisions
import Proofs.M4.HostContents

/-! Each part in a minimum-size submission has small fanout.
The size bound counts the fields of a body even when several
of its declaration records refer to one child. -/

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

def fields (a : graph.Algorithm) := a.arms.val.length + a.properties.val.length

theorem single {α : Type} {xs : List α} (size : α → Nat) {x : α} (mem : x ∈ xs) :
    size x ≤ (xs.map size).sum := by
  obtain ⟨_,_,rfl⟩ := List.append_of_mem mem
  simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons]
  omega

theorem units (small : Short g) :
    2 * g.nodes.val.length + g.bodies.val.length + 2 * g.members.val.length +
      g.patterns.val.length + g.levels.val.length + (g.bodies.val.map fields).sum ≤ 8 ∧
    nodeUnits g ≤ 8 ∧ linkUnits g ≤ 8 := by
  unfold Short nodeUnits linkUnits at small
  unfold nodeUnits linkUnits
  change _ + (g.bodies.val.map fields).sum ≤ 8 at small
  omega

theorem locals (small : Short g) (p : Part) : armWork g p + parentWork g p ≤ 8 := by
  have cap := (units small).1
  cases p <;> simp only [armWork,parentWork] <;> try omega
  case Body i =>
    cases get : body g i with
    | none => exact Nat.zero_le _
    | some a =>
      have bound := single fields (List.mem_of_getElem? (show g.bodies.val[i.val]? = some a from get))
      simp only [Option.map_some,Option.getD_some,Nat.add_zero]
      unfold fields at bound cap
      omega

private theorem property_count (small : Short g) (b : graph.Algorithm) (mem : b ∈ g.bodies.val)
    {ms} (props : List.Forall₂ (memberEdge g) b.properties.val ms) :
    ms.length + (payload b).length + (parents b).length ≤ 19 ∧
    ms.length + (parents b).length ≤ 19 := by
  have slots := (units small).1
  have count := single fields mem
  unfold fields at count slots
  have many := Host.Storage.small_payload b
  have size := props.length_eq
  have high : (parents b).length ≤ 1 := by cases h : b.parent <;> simp [Structural.parents,h]
  omega

theorem degree (small : Short g) (kids : Children g true p (d.children p)) :
    (d.children p).length ≤ 20 := by
  have links := (units small).2.2
  generalize d.children p = arcs at kids ⊢
  cases kids with
  | body get props _ =>
    have := property_count small _ (List.mem_of_getElem? get) props
    simp only [bodyEdges,↓reduceIte,contents,List.length_append,List.length_cons]
    omega
  | level _ get props _ =>
    have := property_count small _ (List.mem_of_getElem? get) props
    simp only [levelEdges,↓reduceIte,levelContents,List.length_append,List.length_cons]
    omega
  | expr _ atoms => exact (Data.fanout atoms links).trans (by decide)
  | rows get | patterns get =>
    have := single (fun v => v.val.length) (List.mem_of_getElem? get)
    unfold linkUnits at links
    rw [List.length_map]
    omega
  | head => simp

theorem edges (small : Short g) (table : Table g d) (all : xs ⊆ d.nodes) :
    (xs.flatMap (destinations d)).length ≤ xs.length * 20 := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    have bound := degree small (table.read _ (all List.mem_cons_self))
    have less := ih (fun _ m => all (List.mem_cons_of_mem _ m))
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    simp only [destinations,List.length_map] at less ⊢
    omega

end RustM4.HostRules.Small
