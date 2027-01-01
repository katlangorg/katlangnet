import Proofs.M4.SourceSheetMovesInitial

/-! No direct read contributes a parameter vote, even when its
spelling coincides with a prelude name. Ordering cannot introduce
a leading fallback below a worksheet term. -/

namespace RustM4.Sheet.SourceSheetMoves

open Aeneas.Std katlang_kernel RustM2 Access.Root SourceSheetPrograms SourceSheetResolution
open katlang_kernel.«structure» katlang_kernel.«structure».inputs

variable {o : Opening} {s : Settled o} {f t : «structure».Facts} {g : graph.Graph}
  {n : graph.Node} {u : scope.Scopes} {xs : List graph.Node} {i : graph.Instance}
  {v w : alloc.vec.Vec graph.Node}

def Direct (o : Opening) (f : «structure».Facts) :=
  ∀ n, Outer o n → ∀ k, Reads o.l.program n k → ∃ m, Points f n (.Direct m)

private theorem leading (p : Outer o n) (f : «structure».Facts) (u : scope.Scopes) (guess) :
    order.Facts.leading f o.l.program u n guess = .ok none := by
  cases p with
  | @constant _ e _ at_ atom =>
    rw [order.Facts.leading,(Admit.expr_iff ..).mpr at_,bind_ok]
    generalize e.term = t at atom ⊢
    cases atom <;> rfl
  | callee _ _ _ read =>
    obtain ⟨_,at_,form⟩ := read
    rw [order.Facts.leading,(Admit.expr_iff ..).mpr at_,bind_ok,form]
  | call at_ form | spread at_ form =>
    rw [order.Facts.leading,(Admit.expr_iff ..).mpr at_,bind_ok,form]

set_option maxHeartbeats 800000 in
private theorem arranged_loop {it guess} (pending : Rest it xs)
    (all : ∀ n ∈ xs, Outer o n) (prior : ∀ n ∈ v.val, Outer o n)
    (run : order.Facts.arranged_loop it f o.l.program u guess v = .ok w) :
    ∀ n ∈ w.val, Outer o n := by
  induction xs generalizing it v with
  | nil =>
    rw [order.Facts.arranged_loop,exhausted pending,bind_ok] at run
    cases Result.ok_injective run
    exact prior
  | cons n xs ih =>
    obtain ⟨j,step,tail⟩ := more pending
    have root := all _ List.mem_cons_self
    have later := fun {v} => ih (v := v) tail (fun i hit => all i (List.mem_cons_of_mem _ hit))
    have go : (do
        let v1 ← alloc.vec.Vec.push v n
        let next ← order.Facts.leading f o.l.program u n guess
        match next with
        | none => order.Facts.arranged_loop j f o.l.program u guess v1
        | some m => do
          let v2 ← alloc.vec.Vec.push v1 m
          order.Facts.arranged_loop j f o.l.program u guess v2) = .ok w →
        ∀ i ∈ w.val, Outer o i := by
      intro call
      obtain ⟨ys,push,call⟩ := returned call
      obtain ⟨_,lead,call⟩ := returned call
      cases Result.ok_injective ((leading root f u guess).symm.trans lead)
      refine later (v := ys) ?_ call
      rw [Host.pushedAny push]
      intro i mem
      rcases List.mem_append.mp mem with old|here
      · exact prior _ old
      cases List.mem_singleton.mp here
      exact root
    rw [order.Facts.arranged_loop,step,bind_ok] at run
    simp only [uncurry_apply_pair] at run
    cases root with
    | @constant _ e _ at_ atom =>
      rw [(Admit.expr_iff ..).mpr at_,bind_ok] at run
      generalize e.term = t at atom run
      cases atom <;> exact go run
    | call at_ form | spread at_ form =>
      rw [(Admit.expr_iff ..).mpr at_,bind_ok,form] at run
      exact go run
    | callee _ _ _ read =>
      obtain ⟨_,at_,form⟩ := read
      rw [(Admit.expr_iff ..).mpr at_,bind_ok,form] at run
      obtain ⟨fallback,_,run⟩ := returned run
      cases fallback
      · exact go run
      obtain ⟨_,_,run⟩ := returned run
      split at run
      · exact later prior run
      exact go run

theorem arranged {l guess} (get : u.levels.val[i.val]? = some l)
    (all : ∀ n ∈ l.occurrences.val, Outer o n)
    (run : order.Facts.arranged f o.l.program u i guess = .ok v) :
    ∀ n ∈ v.val, Outer o n := by
  rw [order.Facts.arranged,(Configured.SourceScheduledTables.level_iff l).mpr get,bind_ok] at run
  obtain ⟨_,start,run⟩ := returned run
  cases Result.ok_injective start
  exact arranged_loop (by simp [Rest]) all (by simp) run

private theorem counted {z} (role : Direct o f) (p : Outer o n)
    (run : inputs.Facts.counted f o.l.program u i n = .ok z) : z = none := by
  cases p with
  | @constant _ e _ at_ atom =>
    rw [inputs.Facts.counted,(Admit.expr_iff ..).mpr at_,bind_ok] at run
    generalize e.term = t at atom run
    cases atom <;> exact (Result.ok_injective run).symm
  | call at_ form | spread at_ form =>
    rw [inputs.Facts.counted,(Admit.expr_iff ..).mpr at_,bind_ok,form] at run
    exact (Result.ok_injective run).symm
  | callee eq get call read =>
    obtain ⟨_,_,hit,res⟩ := role _ (.callee eq get call read) _ read
    obtain ⟨_,at_,form⟩ := read
    rw [inputs.Facts.counted,(Admit.expr_iff ..).mpr at_,bind_ok,form] at run
    obtain ⟨site,_,run⟩ := returned run
    cases site with
    | none => exact (Result.ok_injective run).symm
    | some a =>
      cases h : a.in_open <;>
        simp [h,«structure».Facts.reference,fetch,hit,res] at run <;> exact run.symm

private theorem tally {it votes result} (role : Direct o f) (pending : Rest it xs)
    (all : ∀ n ∈ xs, Outer o n)
    (run : inputs.Facts.tally_loop it f o.l.program u i votes = .ok result) :
    result = votes := by
  induction xs generalizing it with
  | nil =>
    rw [inputs.Facts.tally_loop,exhausted pending,bind_ok] at run
    exact (Result.ok_injective run).symm
  | cons n xs ih =>
    obtain ⟨j,step,tail⟩ := more pending
    rw [inputs.Facts.tally_loop,step,bind_ok] at run
    simp only [uncurry_apply_pair] at run
    obtain ⟨_,one,run⟩ := returned run
    rw [counted role (all _ List.mem_cons_self) one] at run
    exact ih tail (fun i hit => all _ (List.mem_cons_of_mem _ hit)) run

private theorem empty_choice {votes later : Votes} {flag ys}
    (initial : Votes.new = .ok votes)
    (perm : (if flag = true then Votes.reorder votes else .ok votes) = .ok later)
    (choose : Votes.chosen later = .ok ys) : ys.val = [] := by
  rw [Votes.new] at initial
  obtain ⟨_,_,initial⟩ := returned initial
  cases Result.ok_injective initial
  have same : later.order.val = [] := by
    split at perm
    · rw [Votes.reorder,Votes.reorder_loop0,ite_eq_right (by simp),bind_ok] at perm
      simp only [uncurry_apply_pair] at perm
      rw [Votes.reorder_loop1] at perm
      simp [fetch] at perm
      subst later
      rfl
    cases Result.ok_injective perm
    rfl
  rw [Votes.chosen,core.slice.Slice.iter,bind_ok,Votes.chosen_loop] at choose
  have rest : Rest (⟨alloc.vec.Vec.deref later.order,0⟩ : core.slice.iter.Iter Usize) [] :=
    by simp [Rest,same]
  rw [exhausted rest,bind_ok] at choose
  cases Result.ok_injective choose
  rfl

theorem voted {a} (direct : Direct o f) (lookup : f.summaries.val[i.val]? = some a)
    (all : ∀ n ∈ a.detected.val, Outer o n)
    (run : inputs.Facts.reorder_inputs f o.l.program u i = .ok t) :
    ∃ ys : alloc.vec.Vec «structure».Input, ys.val = [] ∧
      t = {f with summaries := RustM3.write f.summaries i {a with inputs := ys}} := by
  rw [inputs.Facts.reorder_inputs,read_summary.mpr lookup,bind_ok] at run
  obtain ⟨votes,cast,run⟩ := returned run
  rw [inputs.Facts.tally] at cast
  obtain ⟨first,fresh,cast⟩ := returned cast
  rw [core.slice.Slice.iter,bind_ok] at cast
  cases tally direct (by simp [Rest]) all cast
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨y,_⟩,kept,run⟩ := returned run
  have eq : f = y := by
    split at kept
    · obtain ⟨_,_,kept⟩ := returned kept
      exact (Prod.mk.inj (Result.ok_injective kept)).1
    exact (Prod.mk.inj (Result.ok_injective kept)).1
  subst y
  obtain ⟨_,perm,run⟩ := returned run
  obtain ⟨ys,choose,run⟩ := returned run
  obtain ⟨⟨x,_⟩,edit,run⟩ := returned run
  cases Option.some.inj ((edit_summary edit).symm.trans lookup)
  exact ⟨ys,empty_choice fresh perm choose,
    (Result.ok_injective run).symm.trans ((Lookup.Census.edited edit _).2)⟩

end RustM4.Sheet.SourceSheetMoves
