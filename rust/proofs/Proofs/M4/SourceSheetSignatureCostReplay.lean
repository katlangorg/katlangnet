import Proofs.M4.SourceSheetSignatureCostSelect

/-! The selected answer is never lifted. Replay still constructs
its reading, but it does not replay a unit. Sealing requests one plan
cell, including on an unsuccessful return from the allocator. -/

namespace RustM4.Sheet.SourceSheetSignatureCost

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution

open signature.replay signature.seal

variable {g h : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {p : overlay.Map}
  {m t : budget.Meter} {b : Bool} {own : graph.Patterns}
  {c d : signature.Selection}

private theorem resolve {lifted} (flat : Flat c.answers)
    (run : signature.replay.resolve g s p c m = .ok (lifted,h,d,t)) :
    lifted = false ∧ h = g ∧ d = c ∧ t = m := by
  obtain ⟨entry,eq,quiet⟩ := flat
  obtain ⟨_,go,stop⟩ := singleIndex entry
  simp only [signature.replay.resolve,eq,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at run
  obtain ⟨absent,blank,run⟩ := returned run
  obtain ⟨⟨_,_,_,_⟩,loop,run⟩ := returned run
  rw [resolve_loop0,go] at loop
  simp only [bind_ok,uncurry_apply_pair] at loop
  have no : absent.lifted = false := by
    rw [signature.shapes.answer] at blank
    obtain ⟨_,_,blank⟩ := returned blank
    cases Result.ok_injective blank
    rfl
  obtain ⟨a,choice,loop⟩ := returned loop
  have plain : a.lifted = false := by
    cases entry with
    | none => cases Result.ok_injective choice; exact no
    | some x => cases Result.ok_injective choice; exact quiet _ rfl
  simp only [bind_ok,plain,Bool.false_eq_true,↓reduceIte,uncurry_apply_pair] at loop
  obtain ⟨_,_,loop⟩ := returned loop
  obtain ⟨_,_,loop⟩ := returned loop
  obtain ⟨_,_,loop⟩ := returned loop
  rw [resolve_loop0,stop,bind_ok] at loop
  cases Result.ok_injective loop
  cases Result.ok_injective run
  exact ⟨rfl,rfl,by rw [←eq],rfl⟩

private theorem plan {params v} (eq : c.system.equations = single (nominal own b))
    (run : signature.seal.Selection.plan c g 0#usize params = .ok v) :
    alloc.vec.Vec.len v.dependencies = 0#usize := by
  rw [signature.seal.Selection.plan,equation eq,bind_ok] at run
  obtain ⟨_,_,run⟩ := returned run
  rw [signature.seal.Selection.plan_loop] at run
  simp [nominal,fetch] at run
  subst v
  rfl

private theorem sealing (eq : c.system.equations = single (nominal own b))
    (nil : c.plans = alloc.vec.Vec.new _) (flat : Flat c.answers)
    (run : signature.seal.Selection.seal c g s m = .ok (d,t)) : Bill m t 0 1 := by
  rw [signature.seal.Selection.seal] at run
  dsimp only at run
  split at run
  · cases Result.ok_injective run; exact (Bill.zero _).more le_rfl (Nat.zero_le _)
  have zero : alloc.vec.Vec.len c.plans = 0#usize := by rw [nil]; rfl
  obtain ⟨x,one,_⟩ := flat
  rw [zero,signature.seal.Selection.seal_loop] at run
  have get : (alloc.vec.Vec.deref c.answers).val[(0#usize : Usize).val]? = some x :=
    by rw [one]; rfl
  simp only [fetch,get,equation eq,bind_ok] at run
  obtain ⟨params,_,run⟩ := returned run
  obtain ⟨v,made,run⟩ := returned run
  have len := plan eq made
  simp only [len,increment,lift,bind_ok] at run
  obtain ⟨⟨ok,u⟩,pay,run⟩ := returned run
  cases ok
  · cases Result.ok_injective run; exact store pay
  obtain ⟨_,_,run⟩ := returned run
  rw [signature.seal.Selection.seal_loop] at run
  have stop : (alloc.vec.Vec.deref c.answers).val[(1#usize : Usize).val]? = none :=
    by rw [one]; rfl
  simp only [fetch,stop,bind_ok] at run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  exact store pay

/-- Both the absent answer's fallback and a recorded answer have
`lifted = false`, so there is no arrangement pass. After sealing,
`marked` still computes the occurrence count, but the marker bit is
clear and the spend and potential walk are skipped. -/
theorem prepareRewrite (ready : Ready g s own c) (rows : Rows g s p) (plain : f.spreads = false)
    (run : signature.prepare_rewrite g s f p c m = .ok (h,d,t)) :
    Bill m t 0 1 := by
  rw [signature.prepare_rewrite] at run
  obtain ⟨⟨lifted,j,a,u⟩,replay,run⟩ := returned run
  obtain ⟨off,graph,sel,time⟩ := resolve ready.answers replay
  subst lifted j a u
  obtain ⟨⟨x,v⟩,finish,run⟩ := returned run
  obtain ⟨same,clock⟩ := close rows ready.uses ready.order finish
  subst v
  obtain ⟨⟨z,w⟩,plans,run⟩ := returned run
  obtain ⟨b,eq⟩ := ready.equations
  have cost := sealing (same.equations.trans eq) (same.plans.trans ready.plans)
    (by rw [same.answers]; exact ready.answers) plans
  obtain ⟨⟨_,_⟩,mark,run⟩ := returned run
  rw [signature.roles.markers.Selection.marked] at mark
  obtain ⟨_,_,mark⟩ := returned mark
  rw [plain] at mark
  cases Result.ok_injective mark
  cases Result.ok_injective run
  exact cost

end RustM4.Sheet.SourceSheetSignatureCost
