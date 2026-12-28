import Proofs.M4.DepthState

namespace RustM4.Structural

open Aeneas.Std katlang_kernel

variable {c : Inspection} {w t u : Walk} {path : Trail} {xs : Jobs}
variable {f : Frame} {prior : Nat} {p : Part}

theorem Extends.trans (a : Extends w t) (b : Extends t u) : Extends w u :=
  ⟨a.length.trans b.length,fun p i hit => b.slots p i (a.slots p i hit)⟩

theorem Finished.back {site site' : Place} {rest rest' : Option (List Arc)} (call : run w c.graph = run t c.graph)
    (keep : Extends w t)
    (wrap : ∀ result, Trace c t path p prior site' rest' result →
      Trace c w path p prior site rest result)
    (done : Finished c t path xs p prior site' rest') :
    Finished c w path xs p prior site rest := by
  rcases done with ⟨err,reply,bad,tr⟩|⟨u,reply,work,ok,memo,height,limit,tr⟩
  · exact .inl ⟨err,call.trans reply,bad,wrap _ tr⟩
  exact .inr ⟨u,call.trans reply,work,ok,keep.trans memo,height,limit,wrap _ tr⟩

theorem limit_space (memo : Memo c.parts w path) :
    w.heights.val.length + 2 ≤ Usize.max := by
  obtain ⟨ys,one,sub,size,_⟩ := memo.registered
  have bound := one.length_le_of_subset (show ys ⊆ c.parts.nodes from fun {_} => sub _)
  rw [←size]
  exact (Nat.add_le_add_right bound 2).trans c.valid.capacity

theorem Inspecting.done (active : Inspecting c w path xs f prior)
    (ended : (c.parts.edges f.part)[f.next.val]? = none) :
    ExactHeight c.parts f.part (f.weight.val + f.longest.val) := by
  have seen := active.checked
  rw [List.take_of_length_le (List.getElem?_eq_none_iff.mp ended)] at seen
  refine ⟨.node (by rw [active.weight];omega) ?_ ?_,active.least⟩
  · intro e whereAt
    rw [active.weight]
    exact Nat.add_le_add_left (seen e whereAt).1 _
  intro e mem
  rw [active.weight,Nat.add_sub_add_left]
  exact (seen e mem).2

theorem discharged (state : Inspecting c w path xs f prior)
    (ended : (c.parts.edges f.part)[f.next.val]? = none) :
    Finished c w path xs f.part prior f.path.nearest (pending c f) := by
  obtain ⟨work,stack,step⟩ := next state.stack state.valid.clean c.graph
  let z := {w with work}
  have memo : Memo c.parts z (f.part::path) := state.valid.memo.work work
  have out := inspection (f := f) (c.valid.arcs _ state.atNode)
  rw [ended] at out
  have edge : Outgoing c.graph z.profile f none := by simpa [z,state.valid.mode] using out
  have stop := finish (w := z) edge (memo.cell state.slot List.mem_cons_self)
  have size : (completed z f).height.val = f.weight.val + f.longest.val := by
    exact RustM3.add_val _ _ (by have := state.total;have := state.paid;have := c.bound;omega)
  have height := state.done ended
  rw [←size] at height
  have close := close_table memo state.fresh state.slot height
  have clean : (completed z f).failure = none := state.valid.clean
  refine .inr ⟨completed z f,?_,stack,⟨close,state.valid.mode,state.valid.cap,clean⟩,
    ⟨?_,fun _ _ h => h⟩,height,?_,?_⟩
  · rw [step _ stop,resume,clean]
  · simp [completed,RustM3.write_val,z]
  · rw [size]
    have := state.paid
    have := state.total
    omega
  unfold pending
  rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp ended)]
  exact Traversal.done

end RustM4.Structural
