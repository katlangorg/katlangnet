import Proofs.M4.Slots
import Proofs.M4.Projected
import Proofs.M4.ResolvedPosition

/-! Compare the result of reading the retained declaration, rewritten body,
and real argument nodes with the older sublanguage embedding. Reaching the
execution call proves agreement. No obligation assumes that an arbitrary
admitted program lies in the executable fragment. -/

namespace RustM4.Items

open Aeneas.Std katlang_kernel RustM2

private theorem eqVec {α : Type} {v w : Vec α}
    (h : v.val = (alloc.vec.Vec.deref w).val) : v = w :=
  alloc.vec.Vec.ext v w (h.trans (deref_val w))

set_option maxHeartbeats 3200000 in
theorem application {a m n w y} (h : projection.application a m n w = .ok (.Ok y)) :
    y = .Application w := by
  rw [projection.application] at h
  obtain ⟨decl,_,h⟩ := returned h
  obtain ⟨proc,_,h⟩ := returned h
  cases declSite : decl.site <;> simp only [declSite] at h
  · simp at h
  obtain ⟨b,read,h⟩ := returned h
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at h
  · simp at h
  have nameEq := same read
  obtain ⟨b,_,h⟩ := returned h
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  obtain ⟨b,_,h⟩ := returned h
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at h
  · simp at h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨b,_,h⟩ := returned h
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  obtain ⟨o,_,h⟩ := returned h
  cases o with
  | none => simp at h
  | some item =>
    obtain ⟨root,_,h⟩ := returned h
    cases t : root.term <;> simp [t] at h
    cases rootSite : root.site <;> simp only [rootSite] at h
    · simp at h
    obtain ⟨b,atUse,h⟩ := returned h
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at h
    · simp at h
    have siteEq := same atUse
    obtain ⟨b,_,h⟩ := returned h
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at h
    · simp at h
    obtain ⟨ps,params,h⟩ := returned h
    cases ps with
    | Err => simp at h
    | Ok p =>
      obtain ⟨row,body,h⟩ := returned h
      cases row with
      | Err => simp at h
      | Ok v =>
        obtain ⟨args,slots,h⟩ := returned h
        cases args with
        | Err => simp at h
        | Ok xs =>
          have hp := eqVec (parameters params)
          have hv := expression body
          have hx := eqVec (supply slots)
          simpa [hp,hv,hx,nameEq,siteEq] using h.symm

theorem published {a id w y} (h : projection.published a id w = .ok (.Ok y)) :
    y = w := by
  rw [projection.published] at h
  obtain ⟨root,_,h⟩ := returned h
  split at h
  · simp at h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨b,_,h⟩ := returned h
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at h
  · simp at h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨b,_,h⟩ := returned h
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at h
  · simp at h
  obtain ⟨o,_,h⟩ := returned h
  cases o with
  | none => simp at h
  | some row =>
    cases w with
    | Literal v =>
      obtain ⟨b,_,h⟩ := returned h
      cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at h
      · simp at h
      obtain ⟨e,_,h⟩ := returned h
      obtain ⟨r,get,h⟩ := returned h
      cases r with
      | Err => simp at h
      | Ok =>
        simpa [literal get] using h.symm
    | Application w =>
      by_cases one : alloc.vec.Vec.len root.properties = 1#usize
      · simp only [one,↓reduceIte] at h
        obtain ⟨m,_,h⟩ := returned h
        cases m with
        | none => simp at h
        | some => exact application h
      simp [one] at h

theorem handoff {t a id p} (h : elaboration.elaborate t a id = .ok (.Ok p)) :
    t.val.length ≤ 4096 ∧ FragmentPlan t a.document (.Ok p) ∧ Agrees a.program id p := by
  rw [elaboration.elaborate] at h
  split at h
  · simp at h
  next room =>
    refine ⟨by simpa [UScalar.lt_equiv] using room,?_⟩
    obtain ⟨first,read,h⟩ := returned h
    cases first with
    | Err => simp at h
    | Ok w =>
      obtain ⟨projected,checked,h⟩ := returned h
      cases projected with
      | Err => simp at h
      | Ok value =>
        have eq := published checked
        subst value
        cases w with
        | Literal =>
          obtain ⟨_,_,h⟩ := returned h
          simp [elaboration.agrees] at h
          subst p
          exact ⟨.literal read,True.intro⟩
        | Application =>
          obtain ⟨program,app,h⟩ := returned h
          cases program with
          | Err => simp at h
          | Ok proc =>
            obtain ⟨bound,whereAt,h⟩ := returned h
            obtain ⟨b,matchPos,h⟩ := returned h
            cases b with
            | false => simp at h
            | true =>
              cases core.result.Result.Ok.inj (Result.ok_injective h)
              exact ⟨.call read app,positions_agree whereAt matchPos⟩

theorem prepared {t a id p} (h : elaboration.elaborate t a id = .ok (.Ok p)) :
    t.val.length ≤ 4096 ∧ FragmentPlan t a.document (.Ok p) :=
  ⟨(handoff h).1,(handoff h).2.1⟩

theorem executed {t a id r} (h : project_execution t a id = .ok (.Ok r)) :
    t.val.length ≤ 4096 ∧ exposure.rows.Exposure.gate a.exposure a.program id = .ok .Ready ∧
    ∃ p, FragmentPlan t a.document (.Ok p) ∧ evaluation.execute p = .ok (.Ok r) := by
  rw [project_execution] at h
  obtain ⟨gate,done,h⟩ := returned h
  cases gate <;> simp at h
  obtain ⟨result,check,h⟩ := returned h
  cases result with
  | Err => simp at h
  | Ok p =>
    obtain ⟨size,accepted⟩ := prepared check
    exact ⟨size,done,p,accepted,h⟩

end RustM4.Items
