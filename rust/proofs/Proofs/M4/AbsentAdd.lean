import Proofs.M4.AbsentEdit

/-! New output rows do not change a previously readable
expression. In particular, dots still enumerate the same fallback
between their receiver and their explicit argument list. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel RustM2 modules

variable {g : graph.Graph} {s u : Walk} {xs ys : List Visit} {x : Visit}
  {i : Usize} {n : graph.Node} {b : graph.Instance} {o : Option graph.Node}

open Lowering
open Host.Storage (cells)
variable {h : graph.Graph} {e : graph.Expression} {r : graph.Rows}

private theorem map_at {α β : Type} {vs ws : List α} {i : Nat} {f : α → β} {v}
    (keep : Keeps vs ws) (hit : vs[i]?.map f = some v) : ws[i]?.map f = some v := by
  obtain ⟨x,get,rfl⟩ := Option.map_eq_some_iff.mp hit
  rw [keep _ _ get]
  rfl

theorem Term.grow (prior : Term g e) (nodes : g.nodes.val.length ≤ h.nodes.val.length)
    (bundles : Keeps g.rows.val h.rows.val) (links : Keeps g.links.val h.links.val) : Term h e := by
  obtain ⟨⟨xs,get,space⟩,callee⟩ := prior
  refine ⟨⟨xs,?_,space⟩,fun f args read => (callee f args read).trans_le nodes⟩
  generalize e.term = t at get ⊢
  cases t with
  | Call | Capture | Select | List => exact map_at bundles get
  | Comparison => exact map_at links get
  | Dot _ _ _ a _ =>
    cases a with
    | none => exact get
    | some => exact map_at bundles get
  | _ => exact get

theorem Growth.inserted {t site} (call : graph.Graph.expression g t site = .ok (n,h))
    (ok : Term g ⟨t,site,site⟩) :
    Growth g h 1 1 ∧ n.val < h.nodes.val.length ∧ g.nodes.val.length ≤ h.nodes.val.length := by
  unfold graph.Graph.expression at call
  obtain ⟨v,push,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have length : v.val.length = g.nodes.val.length + 1 := by simp [Host.pushedAny push]
  refine ⟨⟨⟨?_,fun safe => ⟨safe.blank,fun _ m => safe.rows _ m,?_⟩⟩,?_,
    fun valid a m => Nat.le_succ_of_le (valid a m),rfl,rfl⟩,?_,?_⟩
  · simp [size,length,Nat.add_assoc]
  · intro x hit
    change x ∈ v.val at hit
    have old : Term g x := by
      rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at hit
      rcases hit with seen|rfl
      · exact safe.terms x seen
      exact ok
    exact old.grow (show g.nodes.val.length ≤ v.val.length by omega) (.refl _) (.refl _)
  · simp [cells,length]
    omega
  · simp [length]
  · simp [length]

theorem inserted {t site} (call : graph.Graph.expression g t site = .ok (n,h))
    (ok : Term g ⟨t,site,site⟩) :
    Frame g h 1 ∧ n.val < h.nodes.val.length ∧ g.nodes.val.length ≤ h.nodes.val.length := by
  obtain ⟨growth,rest⟩ := Growth.inserted call ok
  exact ⟨growth.toFrame,rest⟩

theorem Growth.single (call : graph.Graph.single g n = .ok (r,h)) :
    Growth g h 0 2 ∧ r.val < h.rows.val.length ∧
      (∃ v, h.rows.val[r.val]? = some v ∧ v.val = [n]) ∧ h.nodes = g.nodes := by
  unfold graph.Graph.single at call
  obtain ⟨xs,one,call⟩ := returned call
  unfold graph.Graph.bundle at call
  obtain ⟨v,push,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have order := Host.pushedAny push
  have longer : g.rows.val.length ≤ v.val.length := by simp [order]
  refine ⟨⟨⟨le_rfl,fun safe => ⟨safe.blank.trans_le longer,?_,?_⟩⟩,?_,
    fun valid a m => (valid a m).trans (Nat.le_add_right _ _),rfl,rfl⟩,?_,⟨xs,?_,?_⟩,rfl⟩
  · intro a hit
    have row := safe.rows a hit
    exact ⟨row.1.trans_le longer,row.2.trans_le longer⟩
  · exact fun x hit => (safe.terms x hit).grow le_rfl (Keeps.append _ order) (.refl _)
  · simp [cells,order]
    omega
  · simp [order]
  · simp [order]
  · simp [Host.pushedAny one]

theorem single (call : graph.Graph.single g n = .ok (r,h)) :
    Frame g h 0 ∧ r.val < h.rows.val.length ∧
      (∃ v, h.rows.val[r.val]? = some v ∧ v.val = [n]) ∧ h.nodes = g.nodes := by
  obtain ⟨growth,rest⟩ := Growth.single call
  exact ⟨growth.toFrame,rest⟩

end RustM4.Configured.Absent
