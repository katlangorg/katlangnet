import Proofs.M4.SourceWrittenSurveyGates

/-! A returned supply check reads only existing lists. Its exact result
and meter are unchanged when more lists are appended. -/

namespace RustM4.Configured.SourceWrittenSurvey

open Aeneas.Std katlang_kernel Ownership RustM2
open Access.Root (Returns returns_admissible frame_at)
open scoped Access.Root

variable {s : scope.Scopes} {g h : graph.Graph} {x : Roles.Gates}

private theorem items {i v} (more : g.patterns.val <+: h.patterns.val)
    (read : graph.Graph.items g i = .ok v) : graph.Graph.items h i = .ok v := by
  simp only [graph.Graph.items,deref_val,fetch,bind_ok] at read ⊢
  cases atI : g.patterns.val[i.val]? with
  | none => simp [atI] at read
  | some l =>
    rw [SourceRecording.prefix_read more atI]
    rw [atI] at read
    exact read

private theorem located (more : g.patterns.val <+: h.patterns.val) : ∀ k,
    Returns (fun p => walk.PatternWalk.located_loop k h = .ok p) (walk.PatternWalk.located_loop k g) := by
  apply walk.PatternWalk.located_loop.fixpoint_induct g
    (motive := fun loop => ∀ k, Returns (fun p => walk.PatternWalk.located_loop k h = .ok p) (loop k))
  · frame_admissible
  intro loop ih k p call
  obtain ⟨⟨o,w⟩,pop,call⟩ := returned call
  rw [walk.PatternWalk.located_loop.eq_def,pop,bind_ok]
  cases o with
  | none => exact call
  | some y =>
    obtain ⟨l,i⟩ := y
    obtain ⟨v,read,call⟩ := returned call
    obtain ⟨a,step,call⟩ := returned call
    simp only [uncurry_apply_pair,items more read,step,bind_ok]
    cases a with
    | none => exact ih _ _ call
    | some _ => exact call

private theorem pattern_next {k p} (more : g.patterns.val <+: h.patterns.val)
    (call : walk.PatternWalk.next k g = .ok p) : walk.PatternWalk.next k h = .ok p := by
  unfold walk.PatternWalk.next walk.PatternWalk.located at call ⊢
  obtain ⟨q,run,call⟩ := returned call
  obtain ⟨a,inner,run⟩ := returned run
  rw [located more k a inner,bind_ok,run,bind_ok]
  exact call

private theorem supplies (s i) (more : g.patterns.val <+: h.patterns.val) : ∀ m k,
    Returns (fun p => scope.Scopes.supplies_loop h s i m k = .ok p) (scope.Scopes.supplies_loop g s i m k) := by
  apply scope.Scopes.supplies_loop.fixpoint_induct g s i
    (motive := fun loop => ∀ m k, Returns (fun p => scope.Scopes.supplies_loop h s i m k = .ok p) (loop m k))
  · frame_admissible
  intro loop ih m k p call
  obtain ⟨⟨o,k1⟩,pop,call⟩ := returned call
  rw [scope.Scopes.supplies_loop.eq_def,pattern_next more pop,bind_ok]
  cases o with
  | none => exact call
  | some x =>
    cases kind : x.kind <;> simp only [uncurry_apply_pair,kind] at call ⊢
    all_goals try exact ih m k1 p call
    obtain ⟨⟨ok,u⟩,charged,call⟩ := returned call
    rw [charged,bind_ok]
    cases ok with
    | false => exact call
    | true =>
      obtain ⟨opt,select,call⟩ := returned call
      obtain ⟨⟨z,k2,b⟩,checked,call⟩ := returned call
      simp only [uncurry_apply_pair,ite_true,select,checked,bind_ok]
      cases b
      · exact call
      exact ih _ _ p call

theorem Valid.after (known : Valid g s x) (more : g.patterns.val <+: h.patterns.val) :
    Valid h s x := by
  refine ⟨known.aligned,?_⟩
  intro i j b hit
  obtain ⟨m,u,call,clean,paid⟩ := known.entries _ _ _ hit
  refine ⟨m,u,?_,clean,paid⟩
  unfold scope.Scopes.supplies at call ⊢
  obtain ⟨k,start,call⟩ := returned call
  rw [start,bind_ok]
  exact supplies _ _ more m k _ call

end RustM4.Configured.SourceWrittenSurvey
