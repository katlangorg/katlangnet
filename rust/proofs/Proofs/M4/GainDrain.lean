import Proofs.M4.GainEdges

/-! Every pop permanently removes a key. At exhaustion a claim
is established exactly when the initial rules entail it. -/

namespace RustM4.Propagation

open Aeneas.Std katlang_kernel «structure» gain RustM2

variable {g : Net} {e : Evidence} {ps cs todo : List Usize} {k i : Usize}

/-- Each pop removes one unit of the sum of ready and cold keys.
Enqueuing a newly supported key moves it between the two lists. -/
theorem State.drain (s : State g e ps cs []) :
    ∃ z fs, e.propagate_loop0 = .ok (spread z) ∧ State g z [] fs [] ∧ Keeps e z := by
  suffices ∀ n : Nat, ∀ {w us vs}, State g w us vs [] → us.length + vs.length = n →
      ∃ z fs, w.propagate_loop0 = .ok (spread z) ∧ State g z [] fs [] ∧ Keeps w z from
    this _ s rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w us vs initial len
    cases us with
    | nil =>
      refine ⟨w,vs,?_,initial,⟨rfl,rfl,rfl,rfl,rfl⟩⟩
      rw [Evidence.propagate_loop0,initial.stack.nil,bind_ok]
      rfl
    | cons j us =>
      have node := initial.ready j List.mem_cons_self
      obtain ⟨work,pop,ok⟩ := initial.stack.pop
      let entered := {w with ready := work}
      simp only [List.length_cons] at len
      have valid : State g entered us vs (g.wires j) := by
        have room := initial.room
        simp only [List.length_cons] at room
        refine ⟨⟨ok,fun k h => initial.ready k (List.mem_cons_of_mem _ h),initial.unique,
          by omega,initial.slots,initial.initial,initial.sound⟩,?_⟩
        intro a b target
        obtain ⟨r,get,dest,balance,zero⟩ := initial.counters a b target
        refine ⟨r,get,dest,?_,zero⟩
        simpa [credits,Nat.add_assoc] using balance
      obtain ⟨next,ps',cs',call,nd,keep,smaller⟩ :=
        valid.scan node (a := 0#usize) (by simp)
      obtain ⟨last,fs,finish,done,unchanged⟩ := ih _ (by omega : ps'.length + cs'.length < n) nd rfl
      refine ⟨last,fs,?_,done,keep.chain unchanged⟩
      rw [Evidence.propagate_loop0,pop,bind_ok,uncurry_apply_pair]
      change Aeneas.Std.bind (entered.propagate_loop0_loop0 j 0#usize) _ = _
      rw [call,bind_ok]
      exact finish

theorem Presented.start (h : Presented g e ps cs) : State g e ps cs [] := by
  refine ⟨⟨⟨h.stack.1,h.stack.2⟩,fun j w => (h.ready j w).1,h.unique,h.room,?_,?_,?_⟩,?_⟩
  · intro j node
    obtain ⟨c,read⟩ := Option.isSome_iff_exists.mp ((h.keys j).mp node)
    exact ⟨c,read,h.wires _ _ read,by simp [h.cold,node,h.seeds,Holds,read]⟩
  · exact fun j seed mem => (h.cold j |>.mp mem).2 seed
  · intro j node known p cl
    exact cl.1 j (by by_contra no; exact known ((h.cold j).mpr ⟨node,no⟩))
  · intro a j dest
    rw [h.reasons] at dest
    cases read : e.reasons.val[a.val]? with
    | none => simp [read] at dest
    | some r =>
      have key : r.claim = j := by simpa [read] using dest
      obtain ⟨n,done⟩ := h.counts a r read
      exact ⟨r,rfl,key,by simp [n],fun z mem =>
        ((h.cold j).mp mem).2 (key ▸ done z)⟩

/-- Soundness and completeness of the actual worklist computation for the
given rule graph. No termination or post-propagation premise. -/
theorem closure (s : Presented g e ps cs) :
    ∃ z, e.propagate = .ok z ∧ Keeps e z ∧ Stack z.ready [] ∧
      ∀ j, g.node j → (Holds z j ↔ Follows g j) := by
  obtain ⟨z,_,call,done,unchanged⟩ := s.start.drain
  exact ⟨z,by rw [Evidence.propagate,call,bind_ok]; rfl, unchanged,done.stack,
    fun _ present => done.answer present⟩

end RustM4.Propagation
