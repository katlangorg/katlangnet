import Proofs.M4.SourceGainingUses

/-! Each level is indexed at most once. So the recorded expressions of the
indexed levels bound both lists of uses. -/

namespace RustM4.Configured.SourceGaining

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open SourceScheduledSettlement SourceScheduledResolution SourceScheduledReports

local infixl:65 (priority := high) " + " => HAdd.hAdd

/-- The recorded expressions of one level. -/
def recorded (s : scope.Scopes) (i : Nat) : Nat := (s.levels.val[i]?.map occurrences).getD 0

private theorem along {α : Type} (c : α → Nat) (xs : List α) :
    ((List.range xs.length).map fun i => (xs[i]?.map c).getD 0) = xs.map c := by
  apply List.ext_getElem (by simp)
  intro i h _
  simp only [List.length_map,List.length_range] at h
  simp [h]

/-- Different levels record different expressions. -/
private theorem recorded_le {s : scope.Scopes} {xs : List Nat} (once : xs.Nodup)
    (low : ∀ x ∈ xs, x < s.levels.val.length) :
    (xs.map (recorded s)).sum ≤ total occurrences s.levels.val := by
  have all : total occurrences s.levels.val =
      ((List.range s.levels.val.length).map (recorded s)).sum := by
    unfold total
    rw [← along occurrences s.levels.val]
    rfl
  rw [all,← List.sum_toFinset _ once,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  apply Finset.sum_le_sum_of_subset
  intro x hit
  exact Finset.mem_range.mpr (low x (List.mem_toFinset.mp hit))

private theorem count_le {xs : List Nat} {k : Nat} (once : xs.Nodup) (low : ∀ x ∈ xs, x < k) :
    xs.length ≤ k := by
  have := (once.subperm (fun x hit => List.mem_range.mpr (low x hit)) :
    xs.Subperm (List.range k)).length_le
  simpa using this

/-- The index of an operation with the meter `z`, and the levels in it. -/
structure Indexed (g : graph.Graph) (s : scope.Scopes) (z : budget.Meter)
    (u : katlang_kernel.«structure».gain.Uses) : Prop where
  clock : Clocked z u.meter
  filed : Shelved g u.by_name u.by_provider u.edges u.targets
  sound : Aligned u.seen
  levels : ∃ ids : List Nat, ids.Nodup ∧ (∀ i ∈ ids, i < s.levels.val.length) ∧
    (∀ i : Usize, i.val ∈ ids → Entry u.seen i 0#usize ()) ∧
    u.seen.entries.val.length = ids.length ∧
    u.edges.val.length ≤ (ids.map (recorded s)).sum ∧
    u.targets.val.length ≤ (ids.map (recorded s)).sum

variable {g p : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {i : graph.Instance}
  {z : budget.Meter} {u : katlang_kernel.«structure».gain.Uses}

theorem Indexed.meter (h : Indexed g s z u) {m : budget.Meter} (clock : Clocked z m) :
    Indexed g s z {u with meter := m} := ⟨clock,h.filed,h.sound,h.levels⟩

theorem Indexed.new (g : graph.Graph) (s : scope.Scopes) {m : budget.Meter} (clock : Clocked z m) :
    ∃ u, katlang_kernel.«structure».gain.Uses.new m = .ok u ∧ Indexed g s z u ∧ u.meter = m := by
  obtain ⟨t,one,good,nil,_⟩ := Ownership.empty Unit
  obtain ⟨n,two,table⟩ := Table.empty
  unfold katlang_kernel.«structure».gain.Uses.new
  rw [one,bind_ok,two,bind_ok]
  refine ⟨_,rfl,⟨clock,⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩,good,[],?_⟩,rfl⟩
  · simpa using table
  · simp
  · simp
  · simpa using table
  · simp
  · simp
  · simp [nil]

/-- A level adds its uses when the evidence first asks about it. -/
theorem Indexed.index (h : Indexed g s z u) (v : Detector g p s f)
    (few : total occurrences s.levels.val ≤ Usize.max) (low : i.val < g.bodies.val.length) :
    katlang_kernel.«structure».gain.Uses.index u p s f i ⦃ t => Indexed g s z t ∧ t.meter = u.meter ⦄ := by
  obtain ⟨ids,once,inside,present,size,edges,targets⟩ := h.levels
  have here : i.val < s.levels.val.length := v.ground.levels ▸ low
  have short := count_le once inside
  have room : u.seen.entries.val.length < Usize.max := by
    have := v.small
    have := v.ground.levels
    omega
  obtain ⟨fresh,w,put,good,new,law⟩ := Ownership.insert h.sound i 0#usize () room
  unfold katlang_kernel.«structure».gain.Uses.index
  rw [put,bind_ok]
  simp only [uncurry_apply_pair]
  cases fresh with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte] at law ⊢
    subst law
    exact returns rfl ⟨⟨h.clock,h.filed,h.sound,h.levels⟩,rfl⟩
  | true =>
    simp only [↓reduceIte] at law ⊢
    have missing : i.val ∉ ids := fun hit => (new.mp rfl) ⟨(),present i hit⟩
    have once1 : (i.val::ids).Nodup := List.nodup_cons.mpr ⟨missing,once⟩
    have inside1 : ∀ x ∈ i.val::ids, x < s.levels.val.length := by
      intro x hit
      rcases List.mem_cons.mp hit with rfl | old
      · exact here
      · exact inside x old
    have all := recorded_le (s := s) once1 inside1
    rw [List.map_cons,List.sum_cons] at all
    refine via _ (level_runs v.ground low) (fun l ok => ?_)
    have mine : recorded s i.val = l.occurrences.val.length := by
      unfold recorded
      rw [ok.1]
      rfl
    refine via _ (iter_runs l.occurrences) (fun it rest => ?_)
    refine via _ (index_loop v w u.meter i _ it _ _ _ _ rest ok.2 h.filed (by omega) (by omega)) ?_
    rintro ⟨names,edges1,providers,targets1⟩ ⟨filed,one,two⟩
    simp only [uncurry_apply_pair]
    refine returns rfl ⟨⟨h.clock,filed,good,i.val::ids,once1,inside1,?_,?_,?_,?_⟩,rfl⟩
    · intro j hit
      rcases List.mem_cons.mp hit with same | old
      · exact (law.2 _ _ _).mpr (.inr ⟨RustM2.eqval.mpr same,rfl,trivial⟩)
      · exact (law.2 _ _ _).mpr (.inl (present j old))
    · rw [law.1,List.length_append,List.length_singleton,size,List.length_cons]
    · rw [List.map_cons,List.sum_cons]
      dsimp only at one ⊢
      omega
    · rw [List.map_cons,List.sum_cons]
      dsimp only at two ⊢
      omega

/-- The newest use of a name, and the newest target of a provider. -/
theorem Indexed.first_use (h : Indexed g s z u) (i : graph.Instance) (k : graph.Name) :
    katlang_kernel.«structure».gain.Uses.first_use u i k
      ⦃ o => ∀ j, o = some j → j.val < u.edges.val.length ⦄ := by
  obtain ⟨o,run,low⟩ := h.filed.edges.table.get i k
  exact returns (first_use_runs run) low

theorem Indexed.first_target (h : Indexed g s z u) (i j : graph.Instance) :
    katlang_kernel.«structure».gain.Uses.first_target u i j
      ⦃ o => ∀ k, o = some k → k.val < u.targets.val.length ⦄ := by
  obtain ⟨o,run,low⟩ := h.filed.targets.table.get i j
  exact returns (first_target_runs run) low

end RustM4.Configured.SourceGaining
