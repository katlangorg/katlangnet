import Proofs.M4.SourceScheduledSettlementState

/-! Name lookups on the way up. Every level of the parent chain records at
most one wait or one kept answer. -/

namespace RustM4.Configured.SourceScheduledSettlement

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts}
  {c : «structure».solve.Changes} {past : Nat × Nat} {d k cap top : Nat}

theorem exported_runs (q : Ground g s d) (h : Held g f) (i : graph.Instance) (n : graph.Name) :
    «structure».Facts.public_member f g s i n ⦃ o => ∀ m, o = some m →
      m.val < g.members.val.length ⦄ := by
  unfold «structure».Facts.public_member
  step with member_runs q as ⟨found,low⟩
  cases found with
  | none => exact returns rfl (by simp)
  | some m =>
    step with property_runs q (low m rfl) as ⟨p⟩
    split
    · exact returns rfl low
    step with index_runs h.offered as ⟨o,hit⟩
    cases o with
    | none => exact returns rfl (by simp)
    | some x =>
      refine returns rfl ?_
      intro y eq
      obtain ⟨_,_,_,_,_,get⟩ := hit y eq
      exact h.published y (List.mem_of_getElem? get)

theorem declaring_runs (h : Held g f) {n : graph.Name} (low : n.val < g.names.words.val.length) :
    «structure».opens.Offers.impl.declaring f.offers n ⦃ _v => True ⦄ := by
  have read := List.getElem?_eq_getElem (low.trans_le h.words)
  exact returns (by simp [«structure».opens.Offers.impl.declaring,fetch,deref_val,read]; rfl) trivial

theorem candidate_runs (h : Held g f) {i : graph.Instance} (inside : i.val < g.bodies.val.length)
    {n : graph.Name} (low : n.val < g.names.words.val.length) (j : Usize) :
    «structure».opens.Facts.candidate f i n j ⦃ _o => True ⦄ := by
  unfold «structure».opens.Facts.candidate
  step with summary_runs h inside as ⟨x⟩
  step with declaring_runs h low as ⟨v⟩
  split
  · step with get_runs as ⟨o⟩
    cases o with
    | none => exact returns rfl trivial
    | some b =>
      step with index_runs h.provided as ⟨p⟩
      cases p <;> exact returns rfl trivial
  · step with get_runs as ⟨o⟩
    cases o <;> exact returns rfl trivial

theorem breadth_runs (h : Held g f) {i : graph.Instance} (inside : i.val < g.bodies.val.length)
    {n : graph.Name} (low : n.val < g.names.words.val.length) :
    «structure».opens.Facts.breadth f i n ⦃ _o => True ⦄ := by
  unfold «structure».opens.Facts.breadth
  step with summary_runs h inside as ⟨x⟩
  step with declaring_runs h low as ⟨v⟩
  split <;> exact returns rfl trivial

def Counted (g : graph.Graph) (o : «structure».opens.Count) : Prop :=
  match o with
  | .One m => m.val < g.members.val.length
  | _ => True

private theorem count_loop (q : Ground g s d) (h : Held g f) {i : graph.Instance}
    (inside : i.val < g.bodies.val.length) {n : graph.Name}
    (low : n.val < g.names.words.val.length) (last : Usize) : ∀ r (j : Usize) (o) (e),
    last.val ≤ j.val + r → Counted g o →
    «structure».opens.Facts.count_loop f g s i n e last o j ⦃ o z => Counted g o ∧
      z.dependencies = e.dependencies ∧ Quiet z e ⦄ := by
  intro r
  induction r with
  | zero =>
    intro j o e done ok
    rw [«structure».opens.Facts.count_loop.eq_def]
    rw [ite_eq_right (show ¬ j < last by scalar_tac)]
    exact returns rfl ⟨ok,rfl,rfl,rfl⟩
  | succ r ih =>
    intro j o e left ok
    rw [«structure».opens.Facts.count_loop.eq_def]
    split
    case isFalse => exact returns rfl ⟨ok,rfl,rfl,rfl⟩
    case isTrue more =>
    have advance : last.val ≤ (core.num.Usize.saturating_add j 1#usize).val + r := by
      have lt : j.val < last.val := more
      have one : (1#usize : Usize).val = 1 := rfl
      rw [RustM3.add_val _ _ (by scalar_tac),one]
      omega
    step with read_runs as ⟨b,z,deps,answers⟩
    split
    case isFalse => exact returns rfl ⟨ok,deps,answers⟩
    step with candidate_runs h inside low as ⟨p⟩
    cases p with
    | none =>
      step with add_runs as ⟨u,eq⟩
      rw [eq]
      have := ih _ o z advance ok
      simpa only [Quiet,deps,answers.1,answers.2] using this
    | some body =>
      step with exported_runs q h as ⟨m,stored⟩
      cases m with
      | none =>
        step with add_runs as ⟨u,eq⟩
        rw [eq]
        have := ih _ o z advance ok
        simpa only [Quiet,deps,answers.1,answers.2] using this
      | some m =>
        have new : Counted g (.One m) := stored m rfl
        cases o
        case One => ends ⟨trivial,deps,answers⟩
        all_goals
          simp only [bind_ok,Bool.false_eq_true,↓reduceIte]
          step with add_runs as ⟨u,eq⟩
          rw [eq]
          have := ih _ _ z advance new
          simpa only [Quiet,deps,answers.1,answers.2] using this

theorem count_runs (q : Ground g s d) (h : Held g f) {i : graph.Instance}
    (inside : i.val < g.bodies.val.length) {n : graph.Name}
    (low : n.val < g.names.words.val.length) (e : «structure».solve.Changes) :
    «structure».opens.Facts.count f g s i n e ⦃ o z => Counted g o ∧
      z.dependencies = e.dependencies ∧ Quiet z e ⦄ := by
  unfold «structure».opens.Facts.count
  step with breadth_runs h inside low as ⟨last⟩
  exact count_loop q h inside low last last.val 0#usize .None e (by omega) trivial

/-- One level offers a stored member and records one wait or one answer. -/
theorem offers_runs (q : Ground g s d) (h : Held g f) {i : graph.Instance}
    (inside : i.val < g.bodies.val.length) {n : graph.Name}
    (low : n.val < g.names.words.val.length) (fuel : Fuel g past cap top f c (k+1)) :
    «structure».opens.Facts.offers f g s i n c ⦃ r z => Lent g r ∧ Fuel g past cap top f z k ⦄ := by
  unfold «structure».opens.Facts.offers
  step with index_runs h.answers as ⟨hit,found⟩
  cases hit with
  | some r =>
    refine returns rfl ⟨?_,fuel.weaken (Nat.le_succ k)⟩
    obtain ⟨_,_,_,_,_,get⟩ := found r rfl
    exact h.answered r (List.mem_of_getElem? get)
  | none =>
    step with summary_runs h inside as ⟨x⟩
    refine via (fun _ : Bool => True) ?_ (fun closed _ => ?_)
    · split
      · ends trivial
      step with index_runs h.absent as ⟨o⟩
    refine via (fun z => Fuel g past cap top f z k ∧ (closed = true → Fuel g past cap top f z (k+1)))
      ?_ (fun z fits => ?_)
    · cases closed
      · simp only [Bool.false_eq_true,↓reduceIte]
        step with wait_runs fuel inside as ⟨z,ok⟩
        exact ⟨ok,by simp⟩
      · ends ⟨fuel.weaken (Nat.le_succ k),fun _ => fuel⟩
    obtain ⟨left,full⟩ := fits
    step with count_runs q h inside low as ⟨count,y,ok,deps,answers⟩
    have rest := left.keep deps answers
    unfold «structure».solve.Changes.within
    simp only [bind_ok]
    split
    case isFalse => exact returns rfl ⟨trivial,rest⟩
    refine via (fun r => Lent g r) ?_ (fun r stored => ?_)
    · cases count <;> cases closed <;> ends (by trivial)
    cases closed
    · ends ⟨stored,rest⟩
    simp only [↓reduceIte]
    step with breadth_runs h inside low as ⟨b⟩
    split
    case isFalse => exact returns rfl ⟨stored,rest⟩
    have whole := (full rfl).keep deps answers
    obtain ⟨v,push,eq⟩ := RustM2.push y.answers (⟨i,n,r⟩ : «structure».opens.Answer)
      (by have := whole.saved; omega)
    rw [push,bind_ok]
    refine returns rfl ⟨stored,rest.waits,rest.low,?_,?_,?_,rest.offered,rest.account,rest.grown⟩
    · have := whole.saved
      simp only [eq,List.length_append,List.length_singleton]
      omega
    · have := whole.carried
      simp only [eq,List.length_append,List.length_singleton]
      omega
    · simp only [eq,List.mem_append,List.mem_singleton]
      rintro a (hit|rfl)
      · exact rest.found a hit
      · exact stored

/-- The open lookup of one name, on the whole way up. -/
theorem opened_runs (q : Ground g s d) (h : Held g f) {n : graph.Name}
    (low : n.val < g.names.words.val.length) {j : Nat} {o : Option graph.Instance}
    (up : Climb s j o) : ∀ (e) (b : Bool), Fuel g past cap top f e (k+j) →
    «structure».opens.Facts.opened_loop o f g s n e b ⦃ r z => Lent g r ∧ Fuel g past cap top f z k ⦄ := by
  induction up with
  | top =>
    intro e b fuel
    rw [«structure».opens.Facts.opened_loop.eq_def]
    cases b <;> ends ⟨trivial,fuel.weaken (Nat.le_add_right ..)⟩
  | @up j i l read _ ih =>
    intro e b fuel
    have inside : i.val < g.bodies.val.length :=
      q.levels ▸ (List.getElem?_eq_some_iff.mp read).choose
    have parent := (SourceScheduledTables.level_iff (s := s) (i := i) l).mpr read
    rw [«structure».opens.Facts.opened_loop.eq_def]
    step with read_runs as ⟨more,z,deps,answers⟩
    have start := fuel.keep deps answers
    split
    case isFalse => exact returns rfl ⟨trivial,start.weaken (Nat.le_add_right ..)⟩
    step with offers_runs (k := k+j) q h inside low (start.weaken (by omega)) as ⟨r,y,stored,rest⟩
    have short := rest.weaken (Nat.le_add_right k j)
    cases r
    case Pending =>
      simp only [parent,bind_ok]
      exact ih _ _ rest
    case Missing =>
      simp only [parent,bind_ok]
      exact ih _ _ rest
    case Unused => exact stored.elim
    case Parameter => exact stored.elim
    case Direct => exact stored.elim
    all_goals cases b <;> ends ⟨by trivial,short⟩

end RustM4.Configured.SourceScheduledSettlement
