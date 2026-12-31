import Proofs.M4.SourceScheduledSettlementOffers

/-! Resolve the names of one level. A written name costs at most one wait
per level above it and one more for a parameter that may still appear. -/

namespace RustM4.Configured.SourceScheduledSettlement

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts}
  {c : «structure».solve.Changes} {past : Nat × Nat} {d k cap top : Nat}

theorem Climb.inside (q : Ground g s d) {i : graph.Instance} (up : Climb s k (some i)) :
    i.val < g.bodies.val.length := by
  cases up with
  | up read _ => exact q.levels ▸ (List.getElem?_eq_some_iff.mp read).choose

theorem binding_runs (q : Ground g s d) {i : graph.Instance} (inside : i.val < g.bodies.val.length)
    (n : graph.Name) : scope.Scopes.binding s i n ⦃ _o => True ⦄ := by
  unfold scope.Scopes.binding
  step with level_runs q inside as ⟨l⟩
  step with index_runs q.captures as ⟨o⟩
  cases o with
  | some b => ends trivial
  | none =>
    step with index_runs q.inferred as ⟨p⟩
    cases p <;> ends trivial

def Near (g : graph.Graph) (o : Option scope.At) : Prop :=
  match o with
  | some (.Property m) => m.val < g.members.val.length
  | _ => True

theorem here_runs (q : Ground g s d) {i : graph.Instance} (inside : i.val < g.bodies.val.length)
    (n : graph.Name) (chain : scope.Chain) : scope.Scopes.here s i n chain ⦃ o => Near g o ⦄ := by
  have named : ∀ p : Option scope.Binding, (do
      let o ← scope.Scopes.member s i n
      scope.choose p o) ⦃ o => Near g o ⦄ := by
    intro p
    step with member_runs q as ⟨o,low⟩
    unfold scope.choose
    cases p with
    | some b => ends trivial
    | none =>
      cases o with
      | none => ends trivial
      | some m => ends (low m rfl)
  unfold scope.Scopes.here
  refine via (fun _ => True) ?_ (fun b _ => via (fun _ => True) ?_ (fun p _ => named p))
  · cases chain <;> ends trivial
  · split
    · step with level_runs q inside as ⟨l⟩
      refine via (fun _ => True) ?_ (fun e _ => ?_)
      · cases l.ingress with
        | none => ends trivial
        | some x => cases x <;> ends trivial
      · split
        · ends trivial
        · exact binding_runs q inside n
    · exact binding_runs q inside n

def Chosen (g : graph.Graph) (o : Option scope.Declaration) : Prop :=
  match o with
  | some (.Property _ m) => m.val < g.members.val.length
  | _ => True

theorem select_runs (q : Ground g s d) {o : Option graph.Instance} (up : Climb s k o)
    (n : graph.Name) (chain : scope.Chain) :
    scope.Scopes.select_loop o s n chain ⦃ r => Chosen g r ⦄ := by
  induction up with
  | top =>
    rw [scope.Scopes.select_loop.eq_def]
    ends trivial
  | @up j i l read rest ih =>
    have inside := Climb.inside q (.up read rest)
    rw [scope.Scopes.select_loop.eq_def]
    step with here_runs q inside as ⟨a,low⟩
    cases a with
    | none =>
      simp only [(SourceScheduledTables.level_iff (s := s) (i := i) l).mpr read,bind_ok]
      exact ih
    | some a =>
      cases a with
      | Parameter p => ends trivial
      | Property m => ends low

private theorem gain_loop (q : Ground g s d) (h : Held g f) {o : Option graph.Instance} {j : Nat}
    (up : Climb s j o) (n : graph.Name) (chain : scope.Chain) : ∀ c, Fuel g past cap top f c (k+1) →
    «structure».queries.may_gain_parameter_loop o f s n chain c ⦃ _b z => Fuel g past cap top f z k ⦄ := by
  induction up with
  | top =>
    intro c fuel
    rw [«structure».queries.may_gain_parameter_loop.eq_def]
    ends (fuel.weaken (Nat.le_succ k))
  | @up j i l read rest ih =>
    intro c fuel
    have again := ih c fuel
    clear ih
    have inside := Climb.inside q (.up read rest)
    rw [«structure».queries.may_gain_parameter_loop.eq_def]
    simp only [(SourceScheduledTables.level_iff (s := s) (i := i) l).mpr read,bind_ok]
    refine via (fun _ => True) ?_ (fun b _ => ?_)
    · cases chain <;> ends trivial
    split
    on_goal 1 =>
      refine via (fun _ => True) ?_ (fun e _ => ?_)
      · cases l.ingress with
        | none => ends trivial
        | some x => cases x <;> ends trivial
      split
      · exact again
    all_goals
      step with summary_runs h inside as ⟨x⟩
      split
      · exact again
      unfold scope.Scopes.impl.excluded
      step with index_runs q.excluded as ⟨e⟩
      split
      · exact again
      step with index_runs h.candidates as ⟨p⟩
      cases p with
      | none =>
        simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte]
        exact again
      | some u =>
        simp only [Option.isSome_some,↓reduceIte]
        step with wait_runs fuel inside as ⟨z,left⟩
        exact left

theorem gain_runs (q : Ground g s d) (h : Held g f) {i : graph.Instance}
    (inside : i.val < g.bodies.val.length) (n : graph.Name) (chain : scope.Chain)
    (fuel : Fuel g past cap top f c (k+1)) :
    «structure».queries.may_gain_parameter f s i n chain c ⦃ _b z => Fuel g past cap top f z k ⦄ := by
  have up := q.climb i inside
  unfold «structure».queries.may_gain_parameter
  refine via (fun _ => True) ?_ (fun b _ => via (fun o => ∃ j, Climb s j o) ?_ ?_)
  · cases chain <;> ends trivial
  · split
    · ends ⟨_,up⟩
    cases up with
    | up read rest =>
      simp only [(SourceScheduledTables.level_iff (s := s) (i := i) _).mpr read,bind_ok]
      ends ⟨_,rest⟩
  · rintro o ⟨j,up⟩
    exact gain_loop q h up n chain c fuel

/-- One name costs no wait when a scope declares it. -/
theorem resolve_runs (q : Ground g s d) (h : Held g f) {i : graph.Instance}
    (inside : i.val < g.bodies.val.length) {n : graph.Name}
    (low : n.val < g.names.words.val.length) (chain : scope.Chain) (fuel : Fuel g past cap top f c (k+d+1)) :
    «structure».queries.Facts.resolve f g s i n chain c ⦃ r z => Selected g r ∧ Fuel g past cap top f z k ∧
      ∀ m, r = .Direct m → z = c ⦄ := by
  have up := q.climb i inside
  have all := fuel.weaken (j := k) (by omega)
  unfold «structure».queries.Facts.resolve
  step with select_runs q up as ⟨o,stored⟩
  cases o with
  | none =>
    step with gain_runs (k := k+d) q h inside as ⟨pending,z,rest⟩
    refine via (fun _ => True) ?_ (fun b _ => ?_)
    · cases chain <;> ends trivial
    split
    · cases pending <;> ends ⟨trivial,rest.weaken (Nat.le_add_right ..),by simp⟩
    step with opened_runs q h low up as ⟨r,y,lent,left⟩
    cases pending
    · ends ⟨lent.selected,left,by rintro m rfl; exact lent.elim⟩
    · cases r <;> ends ⟨trivial,left,by simp⟩
  | some x =>
    cases x with
    | Parameter p b => ends ⟨trivial,all,by simp⟩
    | Property p m =>
      have m_low : m.val < g.members.val.length := stored
      refine via (fun _ => True) ?_ (fun b _ => ?_)
      · cases chain <;> ends trivial
      split
      · split
        · ends ⟨trivial,all,by simp⟩
        · ends ⟨m_low,all,by simp⟩
      · ends ⟨m_low,all,by simp⟩

end RustM4.Configured.SourceScheduledSettlement
