import Proofs.M4.QueueKeys
import Proofs.M4.SourceScheduledSettlementInputs

/-! Every read of a level votes at most once. So the inputs that detection
chooses and the names that it leaves undecided are never more than the reads
of that level. This holds for every run that returns. -/

namespace RustM4.Configured.SourceReachedSettlement.Still

open Aeneas.Std katlang_kernel RustM2 Ownership Access.Root SourceScheduledSettlement
open katlang_kernel.«structure».inputs

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {v u : Votes} {m : Nat}

/-- Both lists of the votes hold at most `m` entries. -/
def Few (m : Nat) (v : Votes) : Prop := v.values.val.length ≤ m ∧ v.order.val.length ≤ m

private theorem edited {key : Usize} {x : Vote} {back} (run : Votes.edit v key = .ok (x,back))
    (w : Vote) : (back w).values.val.length = v.values.val.length ∧ (back w).order = v.order := by
  cases read : v.values.val[key.val]? with
  | none =>
    have write : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Vote)
        v.values.slice key = .ok (v.values.val[key.val]?,v.values.slice.set_opt key) :=
      RustM3.update _ _
    simp [Votes.edit,lift,alloc.vec.Vec.deref_mut,write,read] at run
  | some y =>
    obtain ⟨⟨_,_⟩,again,_,rfl⟩ := finishes (vote_edit (List.getElem?_eq_some_iff.mp read).choose)
    cases Result.ok_injective (again.symm.trans run)
    exact ⟨by simp [RustM3.write_val],rfl⟩

private theorem pushed {α : Type} {xs ys : alloc.vec.Vec α} {x : α}
    (run : alloc.vec.Vec.push xs x = .ok ys) : ys.val.length = xs.val.length + 1 := by
  rw [appended run]
  simp

private theorem climbed (g : graph.Graph) (s : scope.Scopes) (key : Usize) :
    ∀ n v, Few m v → Returns (Few m) (Votes.record_loop n v g s key) := by
  apply Votes.record_loop.fixpoint_induct g s key
    (motive := fun loop => ∀ n v, Few m v → Returns (Few m) (loop n v))
  · frame_admissible
  intro loop ih n v h u run
  dsimp only at run
  obtain ⟨site,_,run⟩ := returned run
  cases site with
  | none => cases Result.ok_injective run; exact h
  | some edge =>
    dsimp only at run
    cases up : edge.parent with
    | none => rw [up] at run; cases Result.ok_injective run; exact h
    | some parent =>
      rw [up] at run
      obtain ⟨e,_,run⟩ := returned run
      cases term : e.term <;> simp only [term] at run <;>
        try (cases Result.ok_injective run; exact h)
      obtain ⟨⟨x,back⟩,write,run⟩ := returned run
      obtain ⟨w,_,run⟩ := returned run
      obtain ⟨one,two⟩ := edited write w
      exact ih _ _ ⟨by rw [one]; exact h.1,by rw [two]; exact h.2⟩ _ run

private theorem recorded {x : «structure».Input} {e : Option Bool} (h : Few m v)
    (run : «structure».inputs.Votes.record v g s x e = .ok u) : Few (m+1) u := by
  rw [«structure».inputs.Votes.record] at run
  obtain ⟨⟨key,v1⟩,named,run⟩ := returned run
  have first : v1.values.val.length ≤ m + 1 ∧ v1.order.val.length ≤ m := by
    rw [Votes.id] at named
    obtain ⟨o,_,named⟩ := returned named
    cases o with
    | some _ => cases Result.ok_injective named; exact ⟨h.1.trans (Nat.le_succ m),h.2⟩
    | none =>
      obtain ⟨⟨_,_⟩,_,named⟩ := returned named
      obtain ⟨_,_,named⟩ := returned named
      obtain ⟨_,push,named⟩ := returned named
      cases Result.ok_injective named
      exact ⟨by rw [pushed push]; exact Nat.succ_le_succ h.1,h.2⟩
  have wide : Few (m+1) v1 := ⟨first.1,first.2.trans (Nat.le_succ m)⟩
  obtain ⟨⟨v2,b⟩,pick,last⟩ := returned run
  clear run
  have same : v2 = v1 := by
    cases e with
    | none => cases Result.ok_injective pick; rfl
    | some b1 =>
      obtain ⟨_,_,pick⟩ := returned pick
      cases Result.ok_injective pick
      rfl
  subst same
  simp only [uncurry_apply_pair] at last
  split at last
  · cases Result.ok_injective last; exact wide
  split at last
  · obtain ⟨⟨_,back⟩,write,last⟩ := returned last
    cases Result.ok_injective last
    obtain ⟨one,two⟩ := edited write _
    exact ⟨by rw [one]; exact wide.1,by rw [two]; exact wide.2⟩
  obtain ⟨w,_,last⟩ := returned last
  obtain ⟨v3,add,last⟩ := returned last
  refine climbed g s key _ v3 ?_ _ last
  split at add
  · obtain ⟨_,push,add⟩ := returned add
    obtain ⟨_,_,add⟩ := returned add
    obtain ⟨⟨_,back⟩,write,add⟩ := returned add
    cases Result.ok_injective add
    obtain ⟨one,two⟩ := edited write _
    exact ⟨by rw [one]; exact wide.1,by
      rw [two]
      dsimp only
      rw [pushed push]
      exact Nat.succ_le_succ first.2⟩
  cases Result.ok_injective add
  exact wide

private theorem voted (f : «structure».Facts) (g : graph.Graph) (s : scope.Scopes)
    (i : graph.Instance) (runtime : Option Bool) :
    ∀ it v, ∀ (xs : List graph.Node) m, Rest it xs → Few m v →
      Returns (Few (m + xs.length)) (Facts.votes_loop it f g s i v runtime) := by
  apply Facts.votes_loop.fixpoint_induct f g s i runtime
    (motive := fun loop => ∀ it v, ∀ (xs : List graph.Node) m, Rest it xs → Few m v →
      Returns (Few (m + xs.length)) (loop it v))
  · frame_admissible
  intro loop ih it v xs m rest h u run
  dsimp only at run
  cases xs with
  | nil =>
    rw [exhausted rest,bind_ok] at run
    cases Result.ok_injective run
    exact h
  | cons n xs =>
    obtain ⟨next,get,later⟩ := RustM2.more rest
    rw [get,bind_ok] at run
    simp only [uncurry_apply_pair] at run
    have skip : ∀ {w}, loop next v = .ok w → Few (m + (n::xs).length) w := fun {w} run => by
      obtain ⟨a,b⟩ := ih next v xs m later h w run
      simp only [List.length_cons]
      exact ⟨by omega,by omega⟩
    obtain ⟨e,_,run⟩ := returned run
    cases term : e.term <;> simp only [term] at run <;> try exact skip run
    obtain ⟨site,_,run⟩ := returned run
    cases site with
    | none => exact skip run
    | some o =>
      dsimp only at run
      split at run
      · exact skip run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨it2,_⟩,pick,last⟩ := returned run
      clear run
      have same : it2 = next := by
        cases runtime <;> cases Result.ok_injective pick <;> rfl
      subst same
      obtain ⟨_,_,last⟩ := returned last
      obtain ⟨_,_,last⟩ := returned last
      obtain ⟨w,add,last⟩ := returned last
      obtain ⟨a,b⟩ := ih it2 w xs (m+1) later (recorded h add) _ last
      simp only [List.length_cons]
      exact ⟨by omega,by omega⟩

/-- The votes of a body are at most as many as the reads of its level. -/
theorem counted_votes {i : graph.Instance} (run : Facts.votes f g s i = .ok v) :
    Few (span s i) v := by
  rw [Facts.votes] at run
  obtain ⟨w,new,run⟩ := returned run
  obtain ⟨runtime,_,run⟩ := returned run
  obtain ⟨l,level,run⟩ := returned run
  obtain ⟨it,iter,run⟩ := returned run
  have start : Few 0 w := by
    rw [Votes.new] at new
    obtain ⟨_,_,new⟩ := returned new
    cases Result.ok_injective new
    exact ⟨by simp,by simp⟩
  obtain ⟨_,again,pending⟩ := finishes (iter_runs l.occurrences)
  cases Result.ok_injective (again.symm.trans iter)
  have read := (SourceScheduledTables.level_iff _).mp level
  have all := voted f g s i runtime it w _ 0 pending start _ run
  simpa [span,read] using all

private theorem unknown_loop : ∀ it ys, ∀ xs : List Vote, Rest it xs →
    Returns (fun zs => zs.val.length ≤ ys.val.length + xs.length) (Votes.unknown_loop it ys) := by
  apply Votes.unknown_loop.fixpoint_induct
    (motive := fun loop => ∀ it ys, ∀ xs : List Vote, Rest it xs →
      Returns (fun zs => zs.val.length ≤ ys.val.length + xs.length) (loop it ys))
  · frame_admissible
  intro loop ih it ys xs rest zs run
  dsimp only at run
  cases xs with
  | nil =>
    rw [exhausted rest,bind_ok] at run
    cases Result.ok_injective run
    simp
  | cons x xs =>
    obtain ⟨next,get,later⟩ := RustM2.more rest
    rw [get,bind_ok] at run
    simp only [uncurry_apply_pair] at run
    have skip : loop next ys = .ok zs → zs.val.length ≤ ys.val.length + (x::xs).length :=
      fun run => by
        have := ih next ys xs later zs run
        simp only [List.length_cons]
        omega
    split at run
    · split at run
      · obtain ⟨ws,push,run⟩ := returned run
        have := ih next ws xs later zs run
        rw [pushed push] at this
        simp only [List.length_cons]
        omega
      · exact skip run
    · exact skip run

theorem counted_unknown {ys : alloc.vec.Vec graph.Name} (run : Votes.unknown v = .ok ys) :
    ys.val.length ≤ v.values.val.length := by
  rw [Votes.unknown] at run
  obtain ⟨it,iter,run⟩ := returned run
  obtain ⟨_,again,pending⟩ := finishes (iter_runs v.values)
  cases Result.ok_injective (again.symm.trans iter)
  simpa using unknown_loop it _ _ pending _ run

private theorem chosen_loop (i : scope.Index Usize) (v v1 v2) : ∀ it ys, ∀ xs : List Usize,
    Rest it xs → Returns (fun zs => zs.val.length ≤ ys.val.length + xs.length)
      (Votes.chosen_loop it i v v1 v2 ys) := by
  apply Votes.chosen_loop.fixpoint_induct i v v1 v2
    (motive := fun loop => ∀ it ys, ∀ xs : List Usize, Rest it xs →
      Returns (fun zs => zs.val.length ≤ ys.val.length + xs.length) (loop it ys))
  · frame_admissible
  intro loop ih it ys xs rest zs run
  dsimp only at run
  cases xs with
  | nil =>
    rw [exhausted rest,bind_ok] at run
    cases Result.ok_injective run
    simp
  | cons x xs =>
    obtain ⟨next,get,later⟩ := RustM2.more rest
    rw [get,bind_ok] at run
    simp only [uncurry_apply_pair] at run
    obtain ⟨w,_,run⟩ := returned run
    simp only [List.length_cons]
    cases first : w.first with
    | none =>
      rw [first] at run
      have := ih next ys xs later zs run
      omega
    | some y =>
      rw [first] at run
      obtain ⟨ws,push,run⟩ := returned run
      have := ih next ws xs later zs run
      rw [pushed push] at this
      omega

theorem counted_chosen {ys : alloc.vec.Vec «structure».Input} (run : Votes.chosen v = .ok ys) :
    ys.val.length ≤ v.order.val.length := by
  rw [Votes.chosen] at run
  obtain ⟨it,iter,run⟩ := returned run
  obtain ⟨_,again,pending⟩ := finishes (iter_runs v.order)
  cases Result.ok_injective (again.symm.trans iter)
  simpa using chosen_loop _ _ _ _ it _ _ pending _ run

end RustM4.Configured.SourceReachedSettlement.Still
