import Proofs.M4.SourceScheduledChecksChildren
import Proofs.M4.SourceScheduledChecksOffered

/-! The targets of the providers in a table that stays below the address
space. The order of the bodies does not matter, a level met again adds
nothing. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledChecks hiding Stored rowed

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts}

/-- The table holds the providers of the levels met so far. -/
private structure Given (f : «structure».Facts) (t : scope.Index graph.Node) (xs : List Nat) :
    Prop where
  aligned : Aligned t
  once : xs.Nodup
  low : ∀ x ∈ xs, x < f.summaries.val.length
  keys : ∀ (i : graph.Instance), i.val ∈ xs → ∀ y, f.summaries.val[i.val]? = some y →
    ∀ q ∈ y.providers.val, ∃ n, Entry t i q.key n
  size : t.entries.val.length ≤ (xs.map (supply f)).sum

private theorem again {t : scope.Index graph.Node} (ok : Aligned t) {i : graph.Instance}
    (small : t.entries.val.length < Usize.max) :
    ∀ (xs : List «structure».Provider) it, Rest it xs → (∀ q ∈ xs, ∃ n, Entry t i q.key n) →
      exposure.checks.given_loop it i t ⦃ u => u = t ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it rest _
    rw [exposure.checks.given_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl rfl
  | cons q xs ih =>
    intro it rest known
    obtain ⟨jt,get,later⟩ := more rest
    rw [exposure.checks.given_loop.eq_def,get,bind_ok,uncurry_apply_pair]
    dsimp only
    obtain ⟨fresh,u,put,_,new,same⟩ := Ownership.insert ok i q.key q.written small
    have old : fresh = false := by
      cases fresh with
      | false => rfl
      | true => exact ((new.mp rfl) (known q List.mem_cons_self)).elim
    subst old
    simp only [Bool.false_eq_true,↓reduceIte] at same
    rw [put,bind_ok,uncurry_apply_pair,same]
    exact ih jt later fun x hit => known x (List.mem_cons_of_mem _ hit)

private theorem added {i : graph.Instance} : ∀ (xs : List «structure».Provider) it
    (t : scope.Index graph.Node), Rest it xs → Aligned t →
      t.entries.val.length + xs.length ≤ Usize.max →
        exposure.checks.given_loop it i t ⦃ u => Aligned u ∧
          (∀ a b n, Entry t a b n → Entry u a b n) ∧ (∀ q ∈ xs, ∃ n, Entry u i q.key n) ∧
            u.entries.val.length ≤ t.entries.val.length + xs.length ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it t rest ok _
    rw [exposure.checks.given_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨ok,fun _ _ _ h => h,by simp,by simp⟩
  | cons q xs ih =>
    intro it t rest ok room
    simp only [List.length_cons] at room
    obtain ⟨jt,get,later⟩ := more rest
    rw [exposure.checks.given_loop.eq_def,get,bind_ok,uncurry_apply_pair]
    dsimp only
    obtain ⟨fresh,u,put,good,new,same⟩ := Ownership.insert ok i q.key q.written (by omega)
    rw [put,bind_ok,uncurry_apply_pair]
    have facts : (∀ a b n, Entry t a b n → Entry u a b n) ∧ (∃ n, Entry u i q.key n) ∧
        u.entries.val.length ≤ t.entries.val.length + 1 := by
      cases fresh with
      | true =>
        simp only [↓reduceIte] at same
        exact ⟨fun a b n h => (same.2 a b n).mpr (.inl h),
          ⟨_,(same.2 _ _ _).mpr (.inr ⟨rfl,rfl,rfl⟩)⟩,by simp [same.1]⟩
      | false =>
        simp only [Bool.false_eq_true,↓reduceIte] at same
        subst same
        refine ⟨fun _ _ _ h => h,?_,by omega⟩
        by_contra none
        exact absurd (new.mpr none) (by simp)
    obtain ⟨w,run,fine,keep,keys,size⟩ := finishes (ih jt u later good (by omega))
    refine returns run ⟨fine,fun a b n h => keep a b n (facts.1 a b n h),?_,by
      simp only [List.length_cons]; omega⟩
    intro x hit
    rcases List.mem_cons.mp hit with rfl | rest
    · obtain ⟨n,entry⟩ := facts.2.1
      exact ⟨n,keep _ _ _ entry⟩
    · exact keys x rest

private theorem below {xs : List Nat} {n : Nat} (once : xs.Nodup) (low : ∀ x ∈ xs, x < n)
    (w : Nat → Nat) : (xs.map w).sum ≤ ((List.range n).map w).sum := by
  obtain ⟨l,perm,sub⟩ := once.subperm (fun x hit => List.mem_range.mpr (low x hit) :
    xs ⊆ List.range n)
  rw [← (perm.map w).sum_eq]
  exact (sub.map w).sum_le_sum fun _ _ => Nat.zero_le _

/-- One level adds its providers at most once. -/
private theorem given_runs (h : Held p f) (enough : Supplied f) {t : scope.Index graph.Node}
    {xs : List Nat} (q : Given f t xs) {i : graph.Instance} (low : i.val < p.bodies.val.length) :
    exposure.checks.given f i t ⦃ u => ∃ ys, Given f u ys ⦄ := by
  unfold exposure.checks.given
  go summary_runs h low as y ⟨read,_⟩
  dsimp only
  rw [show core.slice.Slice.iter (alloc.vec.Vec.deref y.providers) = .ok ⟨_,0⟩ from rfl,bind_ok]
  have width : supply f i.val = y.providers.val.length := by simp [supply,read]
  by_cases met : i.val ∈ xs
  · have room : t.entries.val.length < Usize.max :=
      lt_of_le_of_lt (q.size.trans (below q.once q.low _)) enough
    obtain ⟨u,run,same⟩ := finishes (again q.aligned room y.providers.val
      ⟨alloc.vec.Vec.deref y.providers,0⟩ (by simp [Rest]) (q.keys i met y read))
    exact returns run ⟨xs,same ▸ q⟩
  · have fits : ((i.val :: xs).map (supply f)).sum < Usize.max :=
      lt_of_le_of_lt (below (List.nodup_cons.mpr ⟨met,q.once⟩) (by
        intro x hit
        rcases List.mem_cons.mp hit with rfl | old
        · rw [h.summaries]; exact low
        · exact q.low x old) _) enough
    simp only [List.map_cons,List.sum_cons,width] at fits
    have size := q.size
    obtain ⟨u,run,fine,keep,keys,bound⟩ := finishes (added (i := i) y.providers.val
      ⟨alloc.vec.Vec.deref y.providers,0⟩ t (by simp [Rest]) q.aligned (by omega))
    refine returns run ⟨i.val :: xs,fine,List.nodup_cons.mpr ⟨met,q.once⟩,?_,?_,?_⟩
    · intro x hit
      rcases List.mem_cons.mp hit with rfl | old
      · rw [h.summaries]; exact low
      · exact q.low x old
    · intro j hit z got r mem
      rcases List.mem_cons.mp hit with same | old
      · cases UScalar.eq_of_val_eq same
        cases Option.some.inj (read.symm.trans got)
        exact keys r mem
      · obtain ⟨n,entry⟩ := q.keys j old z got r mem
        exact ⟨n,keep _ _ _ entry⟩
    · simp only [List.map_cons,List.sum_cons,width]
      omega

private theorem listed_loop (h : Held p f) (enough : Supplied f) :
    ∀ (xs : List graph.Instance) it t ys, Rest it xs → (∀ i ∈ xs, i.val < p.bodies.val.length) →
      Given f t ys → exposure.checks.targets_loop0 it f t ⦃ u => ∃ zs, Given f u zs ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it t ys rest _ q
    rw [exposure.checks.targets_loop0.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨ys,q⟩
  | cons i xs ih =>
    intro it t ys rest low q
    obtain ⟨jt,get,later⟩ := more rest
    rw [exposure.checks.targets_loop0.eq_def,get,bind_ok,uncurry_apply_pair]
    dsimp only
    go given_runs h enough q (low i List.mem_cons_self) as u ⟨zs,next⟩
    exact ih jt u zs later (fun j hit => low j (List.mem_cons_of_mem _ hit)) next

private theorem around_loop (ground : Ground p s 302) (h : Held p f) (enough : Supplied f)
    {k o} (up : Climb s k o) : ∀ t ys, Given f t ys →
      exposure.checks.targets_loop1 o s.levels s.order s.earlier s.start s.regions s.unused
        s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads f t
        ⦃ u => ∃ zs, Given f u zs ⦄ := by
  induction up with
  | top =>
    intro t ys q
    rw [exposure.checks.targets_loop1.eq_def]
    exact returns rfl ⟨ys,q⟩
  | @up k i l read _ ih =>
    intro t ys q
    have low : i.val < p.bodies.val.length :=
      ground.levels ▸ (List.getElem?_eq_some_iff.mp read).choose
    rw [exposure.checks.targets_loop1.eq_def]
    dsimp only
    go given_runs h enough q low as u ⟨zs,next⟩
    rw [(SourceScheduledTables.level_iff (s := s) (i := i) l).mpr read,bind_ok]
    exact ih u zs next

private theorem first_runs (q : Ground p s 302) :
    scope.Scopes.first s ⦃ o => ∀ i, o = some i → i.val < p.bodies.val.length ⦄ := by
  unfold scope.Scopes.first
  dsimp only
  refine via (fun o => o = s.order.val[0]?) (returns (by rfl) (by simp)) fun o same => ?_
  cases o with
  | none => exact returns rfl (by simp)
  | some i =>
    refine returns rfl fun j eq => ?_
    cases Option.some.inj eq
    exact q.listed i (List.mem_of_getElem? same.symm)

/-- The table of the written targets has one entry for each pair. -/
theorem targets_aligned (ground : Ground p s 302) (h : Held p f) (enough : Supplied f) :
    exposure.checks.targets s f ⦃ t => Aligned t ⦄ := by
  unfold exposure.checks.targets
  obtain ⟨t,new,ok,nil,_⟩ := Ownership.empty graph.Node
  rw [new,bind_ok]
  dsimp only
  rw [show core.slice.Slice.iter (alloc.vec.Vec.deref s.order) = .ok ⟨_,0⟩ from rfl,bind_ok]
  have start : Given f t [] := ⟨ok,List.nodup_nil,by simp,by simp,by simp [nil]⟩
  go listed_loop h enough s.order.val ⟨alloc.vec.Vec.deref s.order,0⟩ t [] (by simp [Rest])
    ground.listed start as u ⟨zs,q⟩
  go first_runs ground as o low
  refine via (fun o => ∃ k, Climb s k o) ?_ fun o up => ?_
  · cases o with
    | none => exact returns rfl ⟨0,.top 0⟩
    | some i =>
      dsimp only
      cases ground.climb i (low i rfl) with
      | @up _ _ l read rest =>
        rw [(SourceScheduledTables.level_iff (s := s) (i := i) l).mpr read,bind_ok]
        exact returns rfl ⟨_,rest⟩
  · obtain ⟨v,run,_,fine⟩ := finishes (around_loop ground h enough up.choose_spec u zs q)
    exact returns run fine.aligned

end RustM4.Configured.SourceScheduledReadings
