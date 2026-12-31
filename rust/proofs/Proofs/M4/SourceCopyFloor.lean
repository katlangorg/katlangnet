import Proofs.M4.SourceCopyCredit
import Proofs.M4.SourceCopyFinish

/-! While the copy is running, its writes to bodies must land in the
new suffix. A pending close needs the mapped record and enough space
for its properties. The old arrays stay available for saved reads. -/

namespace RustM4.Clauses.CopyWalk

open Aeneas.Std katlang_kernel materialization.copy

structure Destinations (first : Nat) (g : graph.Graph) (c : Copies) : Prop where
  lower : first ≤ g.bodies.val.length
  mapped : ∀ i j, Ownership.Entry c.bodies i 0#usize j →
    first ≤ j.val ∧ ∃ a, g.bodies.val[j.val]? = some a ∧
      a.properties.val.length ≤ g.members.val.length

structure Retained (a g : graph.Graph) : Prop where
  bodies : a.bodies.val <+: g.bodies.val
  rows : a.rows.val <+: g.rows.val
  links : a.links.val <+: g.links.val
  members : a.members.val <+: g.members.val
  nodes : a.nodes.val <+: g.nodes.val

variable {a g h : graph.Graph} {c d : Copies} {first : Nat}

theorem Destinations.stack (ok : Destinations first g c) (w) :
    Destinations first g {c with work := w} := ⟨ok.lower,ok.mapped⟩

theorem Retained.start (g : graph.Graph) : Retained g g :=
  ⟨List.prefix_refl _,List.prefix_refl _,List.prefix_refl _,List.prefix_refl _,List.prefix_refl _⟩

theorem Retained.enqueued {xs js} (before : Retained a g)
    (step : Enqueued g c h d xs js) : Retained a h := by
  refine ⟨before.bodies.trans step.prefixBefore,?_,?_,?_,?_⟩
  all_goals rw [step.frame]
  · exact before.rows
  · exact before.links
  · exact before.members
  exact before.nodes

theorem Retained.leave {t : graph.Graph} {e : graph.Expression}
    (prior : Retained a g) (step : TermGrowth g t)
    (shape : h = {t with nodes := h.nodes}) (added : h.nodes.val = g.nodes.val ++ [e]) :
    Retained a h := by
  refine ⟨?_,?_,?_,?_,prior.nodes.trans ⟨_,added.symm⟩⟩
  · rw [shape,step.shape]
    exact prior.bodies
  · rw [shape]
    exact prior.rows.trans step.rows
  · rw [shape]
    exact prior.links.trans step.links
  rw [shape,step.shape]
  exact prior.members

theorem Destinations.leave {t : graph.Graph} (prior : Destinations first g c)
    (step : TermGrowth g t) (shape : h = {t with nodes := h.nodes})
    (same : d.bodies = c.bodies) : Destinations first h d := by
  rw [shape,step.shape]
  refine ⟨prior.lower,fun i j hit => prior.mapped i j ?_⟩
  rwa [←same]

variable {o : materialization.Original} {j : graph.Instance} {x y : graph.Algorithm}

theorem Destinations.close (prior : Destinations first g c)
    (read : g.bodies.val[j.val]? = some y)
    (step : ClosedCopy g h o j x y) : Destinations first h c := by
  refine ⟨by rw [step.bodies]; exact prior.lower,?_⟩
  intro k l hit
  obtain ⟨bound,b,get,small⟩ := prior.mapped k l hit
  refine ⟨bound,?_⟩
  by_cases same : l = j
  · subst l
    cases Option.some.inj (read.symm.trans get)
    obtain ⟨v,out,_,_,_,width,_⟩ := step.target
    exact ⟨_,out,by rw [width,step.memberCount]; omega⟩
  exact ⟨b,by rwa [step.others _ same],by rw [step.memberCount]; omega⟩

theorem Retained.close (before : Retained a g) (fresh : a.bodies.val.length ≤ j.val)
    (step : ClosedCopy g h o j x y) : Retained a h := by
  refine ⟨?_,before.rows.trans step.rows,?_,before.members.trans step.members,?_⟩
  · apply List.prefix_iff_getElem?.mpr
    intro k lt
    have low : k < Usize.max := lt_of_lt_of_le lt a.bodies.property
    let l : graph.Instance := Usize.ofNatCore k (by simp [Usize.max,Usize.numBits] at low ⊢; omega)
    have place : l.val = k := rfl
    have other := step.others l (fun e => by rw [e] at place;omega)
    rw [place] at other
    exact other.trans (List.prefix_iff_getElem?.mp before.bodies k lt)
  · rw [step.shape]
    exact before.links
  rw [step.shape]
  exact before.nodes

end RustM4.Clauses.CopyWalk
