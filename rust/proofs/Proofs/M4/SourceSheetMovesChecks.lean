import Proofs.M4.SourceSheetMovesSpelling

/-! Inspect both target scans, the text of the closed list and every
read considered by the detection reporter. -/

namespace RustM4.Sheet.SourceSheetMoves.Audit

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Configured.SourceSettling (Placed)
open Configured.SourceLocating (before)
open Access.Root
open reports.detection

variable {o : Opening} {q : Edited o} {a : Settled o} {n : graph.Node} {k : graph.Name}
  {id : graph.Instance} {d v : reports.Reports} {s u : State} {g : graph.Graph}

variable {x y : «structure».gain.Gains} {e : graph.Expression}

theorem expr (get : g.nodes.val[n.val]? = some e) : graph.Graph.expr g n = .ok e := by
  simp [graph.Graph.expr,fetch,get]

private theorem at_site {r} (call : scope.Scopes.site a.u n = .ok (some r)) :
    r.position ≠ .Open := by
  apply a.order.2.2.2.2.sites n.val
  simp only [scope.Scopes.site,fetch,deref_val,bind_ok] at call
  split at call <;> cases Result.ok_injective call
  assumption

private theorem target_loop {xs : List graph.Node} {it own written}
    (rest : Rest it xs)
    (call : targets_loop it g a.u a.f id own d written = .ok v) : Same d v := by
  induction xs generalizing it with
  | nil =>
    rw [targets_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact .refl _
  | cons n xs ih =>
    obtain ⟨next,get,tail⟩ := more rest
    rw [targets_loop,get,bind_ok] at call
    simp only [uncurry_apply_pair] at call
    obtain ⟨r,site,call⟩ := returned call
    cases r with
    | none => exact ih tail call
    | some r =>
      have away := at_site (a := a) site
      dsimp only at call
      generalize r.position = pos at away call
      cases pos <;> try exact (away rfl).elim
      all_goals simp only [bind_ok,Bool.false_eq_true,↓reduceIte] at call; exact ih tail call

theorem targets_same {own} (call : targets g a.u a.f id own d = .ok v) : Same d v := by
  unfold reports.detection.targets at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨l,_,call⟩ := returned call
  simp only [core.slice.Slice.iter,bind_ok] at call
  exact target_loop (a := a) (xs := l.occurrences.val) (by simp [Rest]) call

theorem read_same (clean : q.a.failure = none) (answers : Answers q.toSettled)
    (get : o.l.program.nodes.val[n.val]? = some e) (form : e.term = .Read k)
    (call : read q.z q.u q.f q.overlay n d x = .ok (v,y)) : Same d v := by
  simp only [reports.detection.read,expr (before (nodes q) get),bind_ok,form] at call
  obtain ⟨r,_,call⟩ := returned call
  cases r with
  | none => cases Result.ok_injective call; exact .refl _
  | some r =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    split at call
    swap
    · cases Result.ok_injective call; exact .refl _
    rcases quiet (a := q.toSettled) clean answers (k := k) ⟨e,get,form⟩ with
      ⟨_,at_,role⟩|⟨_,_,at_,role⟩|⟨_,⟨_,at_,role⟩,off⟩
    all_goals
      simp [«structure».Facts.reference,fetch, *] at call
      exact ⟨by rw [←call.1],by rw [←call.1]⟩

private theorem closed_loop_same {xs : List graph.Node} {it miss}
    (clean : q.a.failure = none) (answers : Answers q.toSettled)
    (rest : Rest it xs) (low : ∀ i ∈ xs, i.val < o.l.program.nodes.val.length)
    (call : closed_loop it q.z q.u q.f q.overlay id d x miss = .ok (v,y)) : Same d v := by
  induction xs generalizing it with
  | nil =>
    rw [closed_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact .refl _
  | cons n xs ih =>
    obtain ⟨next,get,tail⟩ := more rest
    have old := List.getElem?_eq_getElem (low n List.mem_cons_self)
    have again := ih tail (fun i hit => low _ (List.mem_cons_of_mem _ hit))
    rw [closed_loop,get,bind_ok] at call
    simp only [uncurry_apply_pair,expr (before (nodes q) old),bind_ok] at call
    generalize form : (o.l.program.nodes.val[n.val]'(low n List.mem_cons_self)).term = t at call
    cases t <;> try exact again call
    obtain ⟨r,_,call⟩ := returned call
    cases r with
    | none => exact again call
    | some r =>
      dsimp only at call
      split at call
      · exact again call
      rcases quiet (a := q.toSettled) clean answers ⟨_,old,form⟩ with
        ⟨_,at_,role⟩|⟨_,_,at_,role⟩|⟨_,⟨_,at_,role⟩,_⟩ <;>
        simp only [«structure».Facts.reference,fetch,deref_val,bind_ok,at_,role,
          Bool.false_eq_true,↓reduceIte] at call <;> exact again call

theorem closed_same (clean : q.a.failure = none) (answers : Answers q.toSettled)
    (call : closed q.z q.u q.f q.overlay id d x = .ok (v,y)) : Same d v := by
  unfold closed at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨h,get,call⟩ := returned call
  simp only [core.slice.Slice.iter,bind_ok] at call
  exact closed_loop_same clean answers (xs := h.detected.val) (by simp [Rest])
    (summary (a := q.toSettled) get) call

end RustM4.Sheet.SourceSheetMoves.Audit
