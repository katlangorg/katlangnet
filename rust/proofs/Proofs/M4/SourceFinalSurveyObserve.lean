import Proofs.M4.SourceReplayingBegin

/-! Agreement can append an exclusion and change two bits of a reference.
Track those edits on a returned call. No estimate for the waits or the
spare work of the cover is needed here. -/

namespace RustM4.Configured.SourceFinalSurvey

open Aeneas.Std katlang_kernel Ownership Access.Root
open katlang_kernel.«structure» katlang_kernel.«structure».solve
open SourceScheduledSettlement SourceReachedSettlement.Agreed

variable {g : graph.Graph} {s : scope.Scopes} {f t x : «structure».Facts}

/-- The address tables after an agreement observation. -/
private structure Current (g : graph.Graph) (f t : «structure».Facts) : Prop where
  held : Held g t
  offers : t.offers = f.offers
  sums : t.summaries = f.summaries

private theorem Current.ref {i r back} (h : Current g f x) (run : Facts.at x i = .ok (r,back))
    (v : Reference) (same : Refers g r → Refers g v) : Current g f (back v) := by
  have get : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Reference)
      x.references.slice i = .ok (x.references.val[i.val]?,x.references.slice.set_opt i) :=
    RustM3.update _ _
  cases read : x.references.val[i.val]? with
  | none => simp [Facts.at,lift,alloc.vec.Vec.deref_mut,get,read] at run
  | some y =>
    have call : Facts.at x i = .ok (y,fun z => {x with references := RustM3.write x.references i z}) := by
      simp [Facts.at,lift,alloc.vec.Vec.deref_mut,get,read]
      rfl
    cases Result.ok_injective (call.symm.trans run)
    exact ⟨h.held.reference (same (h.held.refers _ (List.mem_of_getElem? read))),h.offers,h.sums⟩

private theorem excluded {a s i n c b u} (h : Current g f x)
    (run : agreement.Cover.exclude_open a g s x i n c = .ok (b,t,u)) : Current g f t := by
  rw [agreement.Cover.exclude_open] at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run; exact h
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case isFalse => cases Result.ok_injective run; exact h
  obtain ⟨absent,_,run⟩ := returned run
  by_cases found : core.option.Option.is_some absent = true
  · simp only [ite_eq_left found] at run
    cases Result.ok_injective run; exact h
  simp only [ite_eq_right found] at run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some _ =>
    obtain ⟨empty,_,run⟩ := returned run
    cases empty with
    | false => cases Result.ok_injective run; exact h
    | true =>
      obtain ⟨⟨_,_⟩,put,run⟩ := returned run
      cases Result.ok_injective run
      exact ⟨{h.held with absent := h.held.absent.inserted put},h.offers,h.sums⟩

private theorem parent (a : agreement.Cover) (g : graph.Graph) (s : scope.Scopes) (n : graph.Name) :
    ∀ o x c b, Current g f x →
      Returns (fun p => Current g f p.2.1) (agreement.Cover.rule_out_loop o a g s x n c b) := by
  apply agreement.Cover.rule_out_loop.fixpoint_induct a g s n
    (motive := fun loop => ∀ o x c b, Current g f x →
      Returns (fun p => Current g f p.2.1) (loop o x c b))
  · frame_admissible
  · intro loop ih o x c b h p run
    dsimp only at run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some i =>
      obtain ⟨⟨_,_,_⟩,step,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      exact ih _ _ _ _ (excluded h step) _ run

set_option maxHeartbeats 1300000 in
private theorem Current.edge {a s i n c b u} (h : Current g f x)
    (run : agreement.Cover.edge a g s x i n c = .ok (b,t,u)) : Current g f t := by
  rw [agreement.Cover.edge] at run
  obtain ⟨e,_,run⟩ := returned run
  generalize e.term = term at run
  cases term <;> try (cases Result.ok_injective run; exact h)
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_,_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨y,_⟩,mark,run⟩ := returned run
  have indexed : Current g f y := by
    split at mark
    · cases Result.ok_injective mark; exact h
    obtain ⟨_,_,mark⟩ := returned mark
    split at mark
    · cases Result.ok_injective mark; exact h
    obtain ⟨_,_,mark⟩ := returned mark
    split at mark
    · cases Result.ok_injective mark; exact h
    obtain ⟨⟨_,_⟩,write,mark⟩ := returned mark
    cases Result.ok_injective mark
    exact h.ref write _ (fun h => {h with})
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run; exact indexed
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · obtain ⟨⟨_,_⟩,write,run⟩ := returned run
    cases Result.ok_injective run
    exact indexed.ref write _ (fun h => {h with})
  cases Result.ok_injective run
  exact indexed

private theorem closing (s g f) : ∀ a m q r,
    Returns (fun p => Worked m p.2) (agreement.Cover.close_loop s a g f m q r) := by
  apply agreement.Cover.close_loop.fixpoint_induct s g f
    (motive := fun loop => ∀ a m q r, Returns (fun p => Worked m p.2) (loop a m q r))
  · frame_admissible
  intro loop ih a m q r p run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact .refl _
  | some id =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_,c⟩,_,run⟩ := returned run
    obtain ⟨⟨flag,b⟩,paid,run⟩ := returned run
    obtain ⟨_,again,more,_⟩ := finishes (certify_runs c m)
    cases Result.ok_injective (again.symm.trans paid)
    simp only [uncurry_apply_pair] at run
    split at run
    swap
    · cases Result.ok_injective run; exact more
    obtain ⟨⟨_,r'⟩,_,run⟩ := returned run
    simp only [uncurry_apply_pair] at run
    split at run
    · obtain ⟨_,stop,run⟩ := returned run
      obtain ⟨_,again,last,_⟩ := finishes (halt_runs b (budget.Stop.Storage r'.max_storage))
      cases Result.ok_injective (again.symm.trans stop)
      cases Result.ok_injective run
      exact more.trans last
    split at run
    · obtain ⟨_,_,run⟩ := returned run
      exact more.trans (ih _ _ _ _ _ run)
    exact more.trans (ih _ _ _ _ _ run)

set_option maxHeartbeats 1300000 in
private theorem applied (a : agreement.Cover) (g : graph.Graph) (s : scope.Scopes)
    (id : graph.Instance) (o : Bool) : ∀ x m b i, Current g f x →
    Returns (fun p => Current g f p.2.1 ∧ Worked m p.2.2) (agreement.Cover.apply_loop a g s x id m o b i) := by
  apply agreement.Cover.apply_loop.fixpoint_induct a g s id o
    (motive := fun loop => ∀ x m b i, Current g f x →
      Returns (fun p => Current g f p.2.1 ∧ Worked m p.2.2) (loop x m b i))
  · frame_admissible
  intro loop ih x m b i h p run
  dsimp only at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨n,_,run⟩ := returned run
  cases n with
  | none => cases Result.ok_injective run; exact ⟨h,.refl _⟩
  | some n =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨e,_,run⟩ := returned run
    obtain ⟨⟨y,_,_,_⟩,named,run⟩ := returned run
    have first : Current g f y := by
      generalize e.term = term at named
      cases term <;> try (cases Result.ok_injective named; exact h)
      obtain ⟨⟨_,_⟩,_,named⟩ := returned named
      obtain ⟨⟨_,_,_⟩,step,named⟩ := returned named
      cases Result.ok_injective named
      split at step
      · obtain ⟨⟨_,_,_⟩,out,step⟩ := returned step
        obtain ⟨_,_,step⟩ := returned step
        cases Result.ok_injective step
        exact parent _ _ _ _ _ _ _ _ h _ out
      cases Result.ok_injective step
      exact h
    obtain ⟨⟨w,_,_⟩,routed,run⟩ := returned run
    have second : Current g f w := by
      split at routed
      · obtain ⟨_,_,routed⟩ := returned routed
        split at routed
        · obtain ⟨_,_,routed⟩ := returned routed
          split at routed
          · obtain ⟨⟨_,_,_⟩,step,routed⟩ := returned routed
            obtain ⟨_,_,routed⟩ := returned routed
            cases Result.ok_injective routed
            exact first.edge step
          cases Result.ok_injective routed; exact first
        cases Result.ok_injective routed; exact first
      cases Result.ok_injective routed; exact first
    obtain ⟨⟨go,_⟩,paid,run⟩ := returned run
    have more : ∀ c v, Changes.certify c m = .ok (go,v) → Worked m v := by
      intro c v pay
      obtain ⟨_,again,next,_⟩ := finishes (certify_runs c m)
      cases Result.ok_injective (again.symm.trans pay)
      exact next
    have firstPay := more _ _ paid
    cases go with
    | true =>
      obtain ⟨done,last⟩ := ih _ _ _ _ second _ run
      exact ⟨done,firstPay.trans last⟩
    | false => cases Result.ok_injective run; exact ⟨second,firstPay⟩

private theorem round (a : agreement.Cover) (g : graph.Graph) (o : Bool)
    (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) : ∀ it x m b, Current g f x →
    Returns (fun p => Current g f p.2.1 ∧ Worked m p.2.2)
      (agreement.observe_loop1 it g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 x m o a b) := by
  apply agreement.observe_loop1.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 o a
    (motive := fun loop => ∀ it x m b, Current g f x →
      Returns (fun p => Current g f p.2.1 ∧ Worked m p.2.2) (loop it x m b))
  · frame_admissible
  intro loop ih it x m b h p run
  dsimp only at run
  obtain ⟨⟨n,_⟩,_,run⟩ := returned run
  cases n with
  | none => cases Result.ok_injective run; exact ⟨h,.refl _⟩
  | some n =>
    obtain ⟨⟨c,_,_⟩,step,run⟩ := returned run
    obtain ⟨next,more⟩ := applied a g _ n o x m false 0#usize h _ step
    cases c <;> obtain ⟨done,last⟩ := ih _ _ _ _ next _ run <;> exact ⟨done,more.trans last⟩

/-- Observing a layer keeps all its address bounds and only charges work. -/
theorem observation_kept {m u : budget.Meter} {o b : Bool} (prior : Held g f)
    (run : agreement.observe g s f m o = .ok (b,t,u)) :
    Held g t ∧ t.offers = f.offers ∧ t.summaries = f.summaries ∧ Worked m u := by
  rw [agreement.observe] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · dsimp only at run
    split at run
    · cases Result.ok_injective run; exact ⟨prior,rfl,rfl,.refl _⟩
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨a,m'⟩,close,run⟩ := returned run
    unfold agreement.Cover.close at close
    obtain ⟨_,_,close⟩ := returned close
    obtain ⟨_,_,close⟩ := returned close
    have more : Worked m m' := closing _ _ _ _ _ _ _ _ close
    simp only [uncurry_apply_pair] at run
    split at run
    · obtain ⟨_,_,run⟩ := returned run
      obtain ⟨next,last⟩ := round _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (show Current g f f from ⟨prior,rfl,rfl⟩) _ run
      exact ⟨next.held,next.offers,next.sums,more.trans last⟩
    cases Result.ok_injective run; exact ⟨prior,rfl,rfl,more⟩
  cases Result.ok_injective run; exact ⟨prior,rfl,rfl,.refl _⟩

end RustM4.Configured.SourceFinalSurvey
