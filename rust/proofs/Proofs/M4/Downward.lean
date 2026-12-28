import Proofs.M4.VertexStep
import Proofs.M4.Bridge

namespace RustM4.Structural

open Aeneas.Std katlang_kernel

variable {c : Inspection} {w t : Walk} {path : Trail} {xs : Jobs}
variable {f : Frame} {prior : Nat} {e : Arc} {extra : Usize}

theorem downward (state : Inspecting c w path xs f prior)
    (edge : (c.parts.edges f.part)[f.next.val]? = some e) :
    ∃ t extra, run w c.graph = run t c.graph ∧ Extends w t ∧
      reached t = reached w ∧ w.heights.val.length = t.heights.val.length ∧
      extra.val = c.parts.extra f.part e.part ∧
      Vertex c t (f.part::path) (.Return (moved f) extra :: xs) e.part (down c.profile f extra e) := by
  obtain ⟨work,tail,step⟩ := next state.stack state.valid.clean c.graph
  let z := {w with work}
  have mode : z.profile = c.profile := state.valid.mode
  have src := c.valid.arcs _ state.atNode
  have out := inspection (f := f) src
  rw [edge,←mode] at out
  have mem := List.mem_of_getElem? edge
  have child := c.valid.closed _ state.atNode _ mem
  have tollAt := transition src (c.valid.arcs _ child)
  let a := toll c.graph c.profile f.part e.part (c.parts.edges e.part)
  have pay : preflight.transition c.graph f.part e.part z.profile = .ok a := by
    rw [mode]
    exact tollAt
  have bound := limit_space (c := c) state.valid.memo
  have width := state.width
  have schedule : Outgoing c.graph z.profile f (some e) := out
  have jobs : Stack z.work xs := tail
  obtain ⟨u,move,stack⟩ := schedule_edge (w := z) schedule pay jobs (by omega)
  rw [mode] at stack
  have link : Descends c.parts f.part e.part := .edge mem
  refine ⟨{z with work := u},a,?_,⟨Nat.le_refl _,fun _ _ h => h⟩,rfl,rfl,
    (toll_value _ _ _ _ _).trans (c.valid.bridges _ state.atNode _ mem).symm,
    ⟨state.valid.memo.work u,mode,state.valid.cap,state.valid.clean⟩,child,?_,stack,?_⟩
  · rw [step _ move]
    simp [resume,z,state.valid.clean]
  · intro r whereAt
    rcases List.mem_cons.mp whereAt with rfl|lower
    · exact link
    exact (state.below r lower).trans link
  · exact width

theorem allows_child (state : Inspecting c w path xs f prior)
    (mem : e ∈ c.parts.edges f.part)
    (fee : extra.val = c.parts.extra f.part e.part) (ok : Allows c f.part prior) :
    Allows c e.part (down c.profile f extra e).prior.val := by
  obtain ⟨h,tree,bound⟩ := ok
  obtain ⟨paid,child⟩ := tree.drop mem
  refine ⟨_,child,?_⟩
  simp only [down,saturated,state.total,state.weight,fee]
  omega

theorem can_return (paid : (down c.profile f extra e).prior.val + t.height.val ≤ c.limit.val) :
    f.path.prior.val + extra.val + t.height.val ≤ c.limit.val := by
  simp only [down,saturated] at paid
  have := c.bound
  omega

end RustM4.Structural
