import Proofs.M4.SourceClauseArrivalRules

/-! Reclassifying a trial may replace the answers. In both paths the snapshot has the domain's keys. -/

namespace RustM4.Configured.SourceClauseArrival.Nesting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Access.Root SourceChoosing
open Ownership (total)
open Ownership.HeadLists

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g h a : graph.Graph} {w u : Nat → Nat} {O : List Nat} {i j : Nat}
  {p q : graph.Pattern} {v z : alloc.vec.Vec graph.Pattern} {ps qs : List graph.Pattern}
  {k l : graph.Patterns} {s : scope.Scopes}

open signature.rounds

variable {x : Ledger g} {z : Ledger h} {r b : Reading} {sys : signature.System}
  {m n : budget.Meter} {keys : Slice signature.Key} {vs : Slice (Option signature.Answer)}
  {ks : List signature.Key} {ys : List (Option signature.Answer)} {o : Option signature.Answer}
  {P : Credit}

open signature.select

theorem Listed.finalize {k} (old : Listed P r.cells.val) (value : ∀ a, o = some a → P k.val a)
    (call : Reading.make_final r k o = .ok b) : Listed P b.cells.val := by
  unfold Reading.make_final at call
  obtain ⟨_,set,call⟩ := returned call
  have next := old.set value set
  cases o
  case' some =>
    obtain ⟨_,_,call⟩ := returned call
    split at call
  all_goals
    obtain ⟨r1,fix,call⟩ := returned call
    have ok : Listed P r1.cells.val := by rw [fix_cells fix]; exact next
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨o,_⟩,_,call⟩ := returned call
    cases o <;> cases Result.ok_injective call <;> exact ok

private theorem fixes : ∀ it r, Returns (fun b => b.cells = r.cells) (Domain.search_loop0 it r) := by
  apply Domain.search_loop0.fixpoint_induct
    (motive := fun loop => ∀ it r, Returns (fun b => b.cells = r.cells) (loop it r))
  · frame_admissible
  intro loop ih it r b call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o with
  | none => cases Result.ok_injective call; rfl
  | some =>
    obtain ⟨_,fix,call⟩ := returned call
    exact (ih _ _ _ call).trans (fix_cells fix)

private theorem narrows (obs) : ∀ it r flag needed,
    Returns (fun b => b.1.cells = r.cells) (Domain.search_loop2 it r flag obs needed) := by
  apply Domain.search_loop2.fixpoint_induct obs
    (motive := fun loop => ∀ it r flag needed, Returns (fun b => b.1.cells = r.cells) (loop it r flag needed))
  · frame_admissible
  intro loop ih it r flag needed b call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o with
  | none => cases Result.ok_injective call; rfl
  | some =>
    obtain ⟨_,_,call⟩ := returned call
    dsimp only at call
    split at call
    · obtain ⟨_,_,call⟩ := returned call
      exact ih _ _ _ _ _ call
    obtain ⟨_,fix,call⟩ := returned call
    split at call
    · exact (ih _ _ _ _ _ call).trans (fix_cells fix)
    obtain ⟨_,_,call⟩ := returned call
    exact (ih _ _ _ _ _ call).trans (fix_cells fix)

private theorem chosen {v : alloc.vec.Vec (Option signature.Answer)}
    (old : Listed P r.cells.val) (paid : Paired P keys.val v.val)
    (call : Domain.search_loop3 ⟨⟨keys,0⟩,0#usize⟩ r v = .ok b) : Listed P b.cells.val := by
  suffices all : ∀ (ks : List signature.Key) (it : Cursor signature.Key) (q : Reading), Rest it.iter ks →
      it.count.val + ks.length ≤ Usize.max → ks = keys.val.drop it.count.val →
      Listed P q.cells.val → Domain.search_loop3 it q v = .ok b → Listed P b.cells.val by
    exact all keys.val ⟨⟨keys,0⟩,0#usize⟩ r (rest_start keys) (by simp) (by simp) old call
  intro ks
  induction ks with
  | nil =>
    intro it q rest _ _ ok run
    rw [Domain.search_loop3.eq_def,last rest,bind_ok] at run
    cases Result.ok_injective run
    exact ok
  | cons k ks ih =>
    intro it q rest room eq ok run
    obtain ⟨it',next,rest',step⟩ := advance rest room
    have read : keys.val[it.count.val]? = some k := by
      have at_ : (keys.val.drop it.count.val)[0]? = some k := by rw [← eq]; rfl
      rw [List.getElem?_drop,Nat.add_zero] at at_
      exact at_
    have tail : ks = keys.val.drop it'.count.val := by
      rw [step]
      simpa [List.drop_drop] using congrArg (List.drop 1) eq
    simp only [List.length_cons] at room
    rw [Domain.search_loop3.eq_def,next,bind_ok] at run
    simp only [uncurry_apply_pair,deref_val,fetch,bind_ok] at run
    cases hit : v.val[it.count.val]? with
    | none => rw [hit] at run; exact ih _ _ rest' (by omega) tail ok run
    | some o =>
      rw [hit] at run
      obtain ⟨_,set,run⟩ := returned run
      exact ih _ _ rest' (by omega) tail (ok.finalize (fun a e => paid _ _ _ read (e ▸ hit)) set) run

theorem search (good : Bare g sys) (zero : Flat g 0) (old : Listed x.allows r.cells.val)
    {d v} (call : Domain.search d g s sys r m = .ok (v,h,b,n)) :
    ∃ z : Ledger h, x.Extends z ∧ Listed z.allows b.cells.val ∧ Paired z.allows d.keys.val v.chosen.val := by
  unfold Domain.search at call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · exact solve good zero old call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,one,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨r1,_,_⟩,two,call⟩ := returned call
  have ready : Listed x.allows r1.cells.val := by
    have eq : r1.cells = r.cells := (narrows _ _ _ _ _ _ two).trans (fixes _ _ _ one)
    rwa [eq]
  obtain ⟨⟨v1,_,_,_⟩,walk,call⟩ := returned call
  obtain ⟨y,step,next,paid⟩ := solve good zero ready walk
  simp only [uncurry_apply_pair] at call
  split at call
  swap
  · cases Result.ok_injective call; exact ⟨y,step,next,paid⟩
  split at call
  swap
  · cases Result.ok_injective call; exact ⟨y,step,next,paid⟩
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · cases Result.ok_injective call; exact ⟨y,step,next,paid⟩
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at call
  obtain ⟨_,fill,call⟩ := returned call
  have used := chosen (keys := alloc.vec.Vec.deref d.keys) (v := v1.chosen) next (by rw [deref_val]; exact paid) fill
  obtain ⟨⟨_,_,_⟩,again,call⟩ := returned call
  obtain ⟨z,more,ok⟩ := classify (step.bare good) (step.1 _ zero) used again
  obtain ⟨_,snap,call⟩ := returned call
  have listed := ok.snapshot snap
  rw [deref_val] at listed
  cases Result.ok_injective call
  exact ⟨z,step.trans more,ok,listed⟩

end RustM4.Configured.SourceClauseArrival.Nesting
