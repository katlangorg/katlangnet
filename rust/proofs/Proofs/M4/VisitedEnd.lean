import Proofs.M4.Visited

/-! Closing a node discharges all outgoing dependencies. An already
seen child still on the spine would form a cycle, ruled out by the
successful structural check even along zero-cost edges. -/

namespace RustM4.Admit.Walk

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph

variable {d : Network} {a : Diagram} {seen finished : List Part}
    {tasks : List Task} {p : Part} {k : Usize}

theorem Progress.endNode (v : Progress d a seen finished (.More p k::tasks))
    (endAt : (d.children p)[k.val]? = none)
    (ok : Below a p 300) (same : (d.children p).Perm (a.edges p)) :
    Progress d a seen (finished ++ [p]) tasks := by
  have up : Spine d a seen (.More p k::tasks) := v.marks
  cases up with
  | more used path rest =>
    refine ⟨.next v.order ?_,?_,rest.ready⟩
    · intro e mem
      have step : Descends a p e.part := .edge (same.mem_iff.mp mem)
      obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
      have limit := List.getElem?_eq_none_iff.mp endAt
      obtain ⟨inside,_⟩ := List.getElem?_eq_some_iff.mp get
      have prev := v.owner.mem_iff.mp (used i (by omega) _ get)
      rcases List.mem_append.mp prev with active|done
      · rcases List.mem_cons.mp active with self|above
        · rw [self] at step
          exact (ok.no_cycle step).elim
        · exact (ok.no_cycle (step.trans (path _ above))).elim
      · exact done
    · rw [←List.append_assoc]
      exact v.owner.trans (List.perm_append_singleton p (trail tasks ++ finished)).symm

theorem Progress.empty (d : Network) (a : Diagram) (p : Part) :
    Progress d a [] [] [.Enter p] :=
  have marks : (∀ q ∈ trail [], Descends a q p) ∧ Spine d a ([] ++ [p]) [] :=
    ⟨(by intro q h;cases h),.nil⟩
  ⟨.start,List.Perm.refl [],marks⟩

theorem Progress.endAll (h : Progress d a seen finished []) :
    Finishes d finished ∧ seen.Perm finished := ⟨h.order,h.owner⟩

end RustM4.Admit.Walk
