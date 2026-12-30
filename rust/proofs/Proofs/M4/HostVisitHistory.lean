import Proofs.M4.HostMemo
import Proofs.M4.PlainCount

/-! When there are no region dependencies, the validator can omit
the memo for a part with only one incoming edge. Count the incoming
edges of the opened parts, including the root occurrence, to justify
that optimization even when the validation stack stops early. -/

namespace RustM4.HostRules.Allowance

open Aeneas.Std katlang_kernel Structural ParentGraph
open scoped Classical

variable {g : graph.Graph} {d : Network} {root q : Part} {ps seen xs : List Part}
    {v z : Validation} {k : ContextKey} {all spent spare : List ContextKey}
    {p tail : Path}

theorem several (flow : Plain.InFlow d root seen (q::ps)) (prior : q ∈ seen)
    (tour : Tour d [] [root] xs) (single : seen.Nodup) (used : seen ⊆ xs) :
    Multiple d root q := by
  obtain ⟨_,perm,part⟩ := single.subperm used
  have monotone : (seen.flatMap (destinations d)).countP (fun a => decide (a = q)) ≤
      (xs.flatMap (destinations d)).countP (fun a => decide (a = q)) := by
    rw [←(perm.flatMap_right (destinations d)).countP_eq (fun a => decide (a = q))]
    exact (part.flatMap _).countP_le
  have positive : 0 < seen.countP (fun a => decide (a = q)) :=
    List.countP_pos_iff.mpr ⟨q,prior,by simp⟩
  refine ⟨xs,tour,?_⟩
  specialize flow q
  simp [List.countP_cons] at flow ⊢
  omega

theorem empty_cut {r : Regions.Store} {parts : List Part}
    (reg : Regions.Storage g d root r parts)
    (exactAt : ∀ n, Regions.Free r q n ↔ Regions.External g d n q)
    (small : r.lists.val.length ≤ 1)
    (cut : Regions.Cut g (fun n => Regions.External g d n q) p tail) : tail = [] := by
  apply cut.only
  apply Regions.Cut.no_reads
  intro n need
  obtain ⟨idx,ns,read,mem⟩ := (exactAt n).mpr need
  have low : idx.val < r.lists.val.length := by
    obtain ⟨_,hit,_⟩ := read.2
    exact (List.getElem?_eq_some_iff.mp hit).choose
  have zero : idx = 0#usize := UScalar.eq_of_val_eq (by simp; omega)
  subst idx
  rw [read.2.same reg.zero] at mem
  cases mem

def Stored (d : Network) (root : Part) (v : Validation) (k : ContextKey) : Prop :=
  Multiple d root k.1 ∨ 1 < v.regions.lists.val.length →
    ∃ r, Coded v.chains.slots.val r k.2 ∧ Visited v.visited k.1 r

structure History (d : Network) (root : Part) (v : Validation)
    (all spent spare : List ContextKey) (ps : List Part) : Prop where
  accounted : ∀ x ∈ all, x ∈ spent ∨ x ∈ spare
  stored : ∀ x ∈ spent, Stored d root v x
  simple : v.regions.lists.val.length ≤ 1 →
    (spent.map Prod.fst).Nodup ∧ (∀ x ∈ spent, x.2 = []) ∧
    (∀ x ∈ spent, Reached d root x.1) ∧ Plain.InFlow d root (spent.map Prod.fst) ps

theorem History.start (v : Validation) (d : Network) (root : Part) (keys : List ContextKey) :
    History d root v keys [] keys [root] :=
  ⟨fun _ h => .inr h,by simp,fun _ => ⟨.nil,by simp,by simp,Plain.InFlow.first d root⟩⟩

theorem History.move (prior : History d root v all spent spare ps)
    (same : z.regions = v.regions)
    (more : ∃ tail, z.chains.slots.val = v.chains.slots.val ++ tail)
    (kept : ∀ q r, Visited v.visited q r → Visited z.visited q r) :
    History d root z all spent spare ps := by
  refine ⟨prior.accounted,?_,by rw [same]; exact prior.simple⟩
  intro x mem active
  rw [same] at active
  obtain ⟨_,code,old⟩ := prior.stored _ mem active
  exact ⟨_,code.grow more,kept _ _ old⟩

theorem History.drop (prior : History d root v all spent spare (q::ps)) :
    History d root v all spent spare ps := by
  refine ⟨prior.accounted,prior.stored,fun small => ?_⟩
  obtain ⟨a,b,c,h⟩ := prior.simple small
  exact ⟨a,b,c,h.dropped⟩

theorem History.skip (prior : History d root v all spent spare (xs ++ ps)) :
    History d root v all spent spare ps := by
  induction xs with
  | nil => exact prior
  | cons _ _ ih => exact ih prior.drop

theorem History.repeat_key (prior : History d root v all spent spare (q::ps))
    (tour : Tour d [] [root] xs) (old : q ∈ spent.map Prod.fst)
    (small : v.regions.lists.val.length ≤ 1) : Multiple d root q := by
  obtain ⟨single,_,used,flow⟩ := prior.simple small
  apply several flow old tour single
  intro x hit
  obtain ⟨k,whereAt,rfl⟩ := List.mem_map.mp hit
  exact (tour.exact _).mpr (used k whereAt)

end RustM4.HostRules.Allowance
