import Proofs.M4.SourceClauseArrivalPartitions

/-! Survey and boundary edits change reads. The own list of each equation stays flat. -/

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
variable {c d : signature.Selection}

private theorem survey_loop (g s f t) : ∀ it c m (x : Ledger g) (r : Reading),
    ReadyFor x c r → Returns (fun p => ReadyFor x p.1 r)
      (signature.equations.Selection.survey_loop it c g s f t m) := by
  apply signature.equations.Selection.survey_loop.fixpoint_induct g s f t
    (motive := fun loop => ∀ it c m (x : Ledger g) (r : Reading), ReadyFor x c r →
      Returns (fun p => ReadyFor x p.1 r) (loop it c m))
  · frame_admissible
  intro loop ih it c m x r old out call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o with
  | none => cases Result.ok_injective call; exact old
  | some =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨d,_⟩,run,call⟩ := returned call
    have same := (prior% SourceFinalSurveyClosing Configured.SourceFinalSurvey.references_fixed)
      _ _ _ _ _ _ _ _ run
    have answers : d.answers = c.answers := same.2
    have body : d.system.equations.val.map (·.own) = c.system.equations.val.map (·.own) := same.1.1
    refine ih _ _ _ x r ⟨?_,old.2.1,by rw [answers]; exact old.2.2.1,old.2.2.2⟩ _ call
    intro e mem
    have hit : e.own ∈ c.system.equations.val.map (·.own) := by rw [← body]; exact List.mem_map_of_mem mem
    obtain ⟨z,seen,eq⟩ := List.mem_map.mp hit
    rw [← eq]
    exact old.1 z seen

theorem survey {f t} (old : ReadyFor x c r)
    (call : signature.equations.Selection.survey c g s f t keys m = .ok (d,n)) :
    ReadyFor x d r := by
  unfold signature.equations.Selection.survey at call
  obtain ⟨_,_,call⟩ := returned call
  exact survey_loop _ _ _ _ _ _ _ x r old _ call

theorem boundaries {i} (old : ReadyFor x c r)
    (call : Selection.boundaries c s keys i = .ok d) : ReadyFor x d r := by
  suffices all : ∀ it c, ReadyFor x c r → Returns (fun d => ReadyFor x d r)
      (Selection.boundaries_loop0 it c s i) by
    unfold Selection.boundaries at call
    obtain ⟨_,_,call⟩ := returned call
    exact all _ c old _ call
  apply Selection.boundaries_loop0.fixpoint_induct s i
    (motive := fun loop => ∀ it c, ReadyFor x c r → Returns (fun d => ReadyFor x d r) (loop it c))
  · frame_admissible
  intro loop ih it c ok out run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact ok
  | some k =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨reads,_,run⟩ := returned run
    obtain ⟨⟨e,back⟩,edit,run⟩ := returned run
    obtain ⟨read,rfl⟩ := SourceFinalPlans.edit_ran edit
    refine ih _ _ ?_ out run
    refine ⟨?_,ok.2⟩
    intro a hit
    change a ∈ (RustM3.write c.system.equations k {e with reads := reads}).val at hit
    rw [RustM3.write_val] at hit
    rcases List.mem_or_eq_of_mem_set hit with mem | rfl
    · exact ok.1 _ mem
    exact ok.1 e (List.mem_of_getElem? read)

theorem turn {i j first failure flag} (old : ReadyFor x c r)
    (call : Selection.record_turn c i j first failure = .ok (flag,d)) : ReadyFor x d r := by
  unfold Selection.record_turn at call
  cases failure with
  | none =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call; exact old
  | some =>
    dsimp only at call
    split at call
    · obtain ⟨_,_,call⟩ := returned call
      split at call <;> cases Result.ok_injective call <;> exact old
    cases Result.ok_injective call; exact old

theorem discard (old : ReadyFor x c r) (call : Selection.discard_answers c keys = .ok d) :
    ReadyFor x d r := by
  suffices all : ∀ it c, ReadyFor x c r → Returns (fun d => ReadyFor x d r)
      (Selection.discard_answers_loop it c) by
    unfold Selection.discard_answers at call
    obtain ⟨_,_,call⟩ := returned call
    exact all _ c old _ call
  apply Selection.discard_answers_loop.fixpoint_induct
    (motive := fun loop => ∀ it c, ReadyFor x c r → Returns (fun d => ReadyFor x d r) (loop it c))
  · frame_admissible
  intro loop ih it c ok out run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact ok
  | some k =>
    simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,held] at run
    cases hit : c.answers.val[k.val]? with
    | none =>
      rw [hit] at run
      simp only [RustM3.Slots.untouched] at run
      exact ih _ _ ok _ run
    | some =>
      rw [hit] at run
      refine ih _ _ ?_ _ run
      refine ⟨ok.1,ok.2.1,?_,ok.2.2.2⟩
      change Listed x.allows (RustM3.write c.answers k none).val
      rw [RustM3.write_val]
      intro i a get
      by_cases eq : k.val = i
      · subst i
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hit).choose] at get
        cases get
      rw [List.getElem?_set_ne eq] at get
      exact ok.2.2.1 _ _ get

end RustM4.Configured.SourceClauseArrival.Nesting
