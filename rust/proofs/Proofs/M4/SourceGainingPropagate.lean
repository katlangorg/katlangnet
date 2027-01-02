import Proofs.M4.SourceGainingSupport

/-! The propagation of the known claims. Each round takes one claim from
`ready`, and a claim enters `ready` only when it gets fixed. So the claims in
`ready` and the claims that are not fixed yet fall together. -/

namespace RustM4.Configured.SourceGaining

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open SourceScheduledSettlement SourceScheduledResolution SourceScheduledReports

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g : graph.Graph} {s : scope.Scopes} {z : budget.Meter} {b n : Nat}
  {u : katlang_kernel.«structure».gain.Uses} {e : «structure».gain.Evidence}
  {ts : List (Usize × «structure».gain.Check)} {rs : List Usize}

/-- A reason changes and the number of reasons stays. -/
private theorem Backed.recount (h : Backed g b e ts rs) (i : Usize) (x : «structure».gain.Reason) :
    Backed g b {e with reasons := RustM3.write e.reasons i x} ts rs := by
  refine {h with reasons := ?_}
  dsimp only
  rw [RustM3.write_val,List.length_set]
  exact h.reasons

/-- The reasons that depend on one claim. -/
private def reach (e : «structure».gain.Evidence) (i : Usize) : Nat :=
  ((e.claims.val[i.val]?).map fun c => c.dependents.val.length).getD 0

private theorem scan (room : b < Usize.max) (known : Usize) : ∀ (k : Nat)
    (e : «structure».gain.Evidence) (rs : List Usize) (i : Usize), Backed g b e ts rs →
    reach e known - i.val ≤ k → ∃ u us,
      «structure».gain.Evidence.propagate_loop0_loop0 e known i = .ok (parts u) ∧
      Backed g b u ts us ∧ us.length + loose u.claims.val = rs.length + loose e.claims.val := by
  intro k
  induction k with
  | zero =>
    intro e rs i h left
    refine ⟨e,rs,?_,h,rfl⟩
    rw [«structure».gain.Evidence.propagate_loop0_loop0.eq_def]
    simp only [fetch,deref_val,bind_ok]
    cases read : e.claims.val[known.val]? with
    | none => rfl
    | some c =>
      have over : c.dependents.val.length ≤ i.val := by
        unfold reach at left
        rw [read] at left
        simp only [Option.map_some,Option.getD_some] at left
        omega
      simp only [List.getElem?_eq_none over]
      rfl
  | succ k ih =>
    intro e rs i h left
    rw [«structure».gain.Evidence.propagate_loop0_loop0.eq_def]
    simp only [fetch,deref_val,bind_ok]
    cases read : e.claims.val[known.val]? with
    | none => exact ⟨e,rs,rfl,h,rfl⟩
    | some c =>
      dsimp only
      cases next : c.dependents.val[i.val]? with
      | none => exact ⟨e,rs,rfl,h,rfl⟩
      | some edge =>
        have low := (List.getElem?_eq_some_iff.mp next).choose
        have size : reach e known = c.dependents.val.length := by
          unfold reach
          rw [read]
          rfl
        have step : (core.num.Usize.saturating_add i 1#usize).val = i.val + 1 := by
          have : (1#usize : Usize).val = 1 := rfl
          have := c.dependents.property
          have := RustM3.add_val i 1#usize
          omega
        have on : ∀ y ys, Backed g b y ts ys → (∀ j : Nat, (y.claims.val[j]?).map (·.dependents) =
            (e.claims.val[j]?).map (·.dependents)) → ∃ u us,
            «structure».gain.Evidence.propagate_loop0_loop0 y known
              (core.num.Usize.saturating_add i 1#usize) = .ok (parts u) ∧
            Backed g b u ts us ∧ us.length + loose u.claims.val = ys.length + loose y.claims.val := by
          intro y ys good same
          refine ih y ys _ good ?_
          have keep : reach y known = reach e known := by
            have := congrArg (fun o => (o.map fun v : alloc.vec.Vec Usize => v.val.length).getD 0)
              (same known.val)
            unfold reach
            simpa only [Option.map_map,Function.comp_def] using this
          rw [keep,step]
          omega
        have edit : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice
            «structure».gain.Reason) e.reasons.slice edge =
              .ok (e.reasons.val[edge.val]?,e.reasons.slice.set_opt edge) := RustM3.update _ _
        simp only [lift,bind_ok,alloc.vec.Vec.deref_mut,uncurry_apply_pair,edit]
        cases why : e.reasons.val[edge.val]? with
        | none =>
          dsimp only
          rw [bind_ok]
          obtain ⟨u,us,run,good,same⟩ := on e rs h (fun _ => rfl)
          refine ⟨u,us,?_,good,same⟩
          have whole : ({e with reasons := ⟨e.reasons.slice.set_opt edge none⟩} :
              «structure».gain.Evidence) = e :=
            congrArg (fun v => {e with reasons := v}) (RustM3.Slots.untouched e.reasons edge)
          exact (congrArg (fun y => «structure».gain.Evidence.propagate_loop0_loop0 y known
            (core.num.Usize.saturating_add i 1#usize)) whole).trans run
        | some reason =>
          dsimp only
          split
          · obtain ⟨y,ys,fix,good,less,same⟩ := (h.recount edge {reason with
              remaining := core.num.Usize.saturating_sub reason.remaining 1#usize}).establish room
                reason.claim
            obtain ⟨u,us,run,last,eq⟩ := on y ys good same
            refine ⟨u,us,?_,last,eq.trans less⟩
            unfold RustM3.write at fix
            rw [fix,bind_ok]
            exact run
          · rw [bind_ok]
            obtain ⟨u,us,run,last,eq⟩ := on _ rs (h.recount edge {reason with
              remaining := core.num.Usize.saturating_sub reason.remaining 1#usize}) (fun _ => rfl)
            exact ⟨u,us,run,last,eq⟩

private theorem drain (room : b < Usize.max) : ∀ (k : Nat) (e : «structure».gain.Evidence)
    (rs : List Usize), Backed g b e ts rs → rs.length + loose e.claims.val ≤ k →
    ∃ u, «structure».gain.Evidence.propagate_loop0 e = .ok (parts u) ∧ Backed g b u ts [] := by
  intro k
  induction k with
  | zero =>
    intro e rs h left
    cases rs with
    | cons r rs => simp at left
    | nil =>
      refine ⟨e,?_,h⟩
      rw [«structure».gain.Evidence.propagate_loop0.eq_def,h.ready.nil,bind_ok]
      rfl
  | succ k ih =>
    intro e rs h left
    rw [«structure».gain.Evidence.propagate_loop0.eq_def]
    cases rs with
    | nil =>
      refine ⟨e,?_,h⟩
      rw [h.ready.nil,bind_ok]
      rfl
    | cons r rs =>
      rw [List.length_cons] at left
      obtain ⟨q,pop,rest⟩ := h.ready.pop
      have once := h.once
      rw [List.length_cons] at once
      have fewer : rs.length + loose e.claims.val ≤ b := by omega
      have popped : Backed g b {e with ready := q} ts rs := {h with ready := rest, once := fewer}
      obtain ⟨y,ys,run,good,same⟩ := scan room r _ _ rs 0#usize popped le_rfl
      obtain ⟨u,done,last⟩ := ih y ys good (by dsimp only at same; omega)
      refine ⟨u,?_,last⟩
      rw [pop,bind_ok]
      simp only [uncurry_apply_pair]
      rw [run,bind_ok]
      exact done

/-- The propagation always ends. -/
theorem Ready.propagate (h : Ready g s z b n u e) (limit : z.max_storage.val ≤ 16777216) :
    «structure».gain.Evidence.propagate e ⦃ y => Ready g s z b n u y ⦄ := by
  obtain ⟨ts,rs,good,few⟩ := h.proof
  have := small limit
  have := h.stands
  obtain ⟨y,run,last⟩ := drain (by omega) _ e rs good le_rfl
  unfold «structure».gain.Evidence.propagate
  rw [run,bind_ok]
  exact returns rfl ⟨h.uses,h.paid,ts,[],last,few⟩

end RustM4.Configured.SourceGaining
