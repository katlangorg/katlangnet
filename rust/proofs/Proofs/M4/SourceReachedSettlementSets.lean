import Proofs.M4.SourceScheduledSettlementSteps
import Proofs.M4.SourceScheduledSettlementNames
import Proofs.M4.SourceScheduledSettlementCharges

/-! The sets and the log of one agreement round. A set names stored bodies
once, so it never outgrows the program. Every later wait of the log belongs
to a body that was paid for before it entered a set. -/

namespace RustM4.Configured.SourceReachedSettlement.Agreed

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open katlang_kernel.«structure».solve (Changes Changes.reserve Changes.wait)

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {b d : Nat}
  {x y z : «structure».agreement.Set} {i : graph.Instance}

/-- A set names stored bodies, each of them once. -/
structure Fits (b : Nat) (x : «structure».agreement.Set) : Prop where
  keys : Aligned x.seen
  count : x.seen.entries.val.length = x.ids.val.length
  low : ∀ i ∈ x.ids.val, i.val < b
  once : x.ids.val.Nodup
  known : ∀ i ∈ x.ids.val, Entry x.seen i 0#usize ()

theorem Fits.size (h : Fits b x) : x.ids.val.length ≤ b := by
  have part : (x.ids.val.map (·.val)).Subperm (List.range b) := by
    refine List.subperm_of_subset ?_ ?_
    · exact h.once.map fun _ _ eq => UScalar.eq_of_val_eq eq
    · intro k hit
      obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hit
      exact List.mem_range.mpr (h.low i mem)
  simpa using part.length_le

theorem Fits.same (h : Fits b x) (ids : y.ids = x.ids) (seen : y.seen = x.seen) : Fits b y := by
  obtain ⟨a,c,l,o,k⟩ := h
  exact ⟨by rwa [seen],by rwa [seen,ids],by rwa [ids],by rwa [ids],by rwa [ids,seen]⟩

theorem empty_runs (b : Nat) :
    «structure».agreement.Set.empty ⦃ x => Fits b x ∧ x.ids.val = [] ⦄ := by
  obtain ⟨t,make,keys,none,_⟩ := Ownership.empty Unit
  unfold «structure».agreement.Set.empty
  rw [make,bind_ok]
  exact returns rfl ⟨⟨keys,by simp [none],by simp,by simp,by simp⟩,by simp⟩

theorem join_runs (h : Fits b x) (few : b < Usize.max) (low : i.val < b) :
    «structure».agreement.Set.add x i ⦃ z => Fits b z ∧ z.ids.val.length ≤ x.ids.val.length + 1 ⦄ := by
  have size := h.size
  obtain ⟨fresh,u,run,keys,new,rest⟩ := Ownership.insert h.keys i 0#usize ()
    (by rw [h.count]; omega)
  unfold «structure».agreement.Set.add
  rw [run,bind_ok]
  cases fresh with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte] at rest
    subst rest
    exact returns rfl ⟨h,Nat.le_succ _⟩
  | true =>
    simp only [↓reduceIte] at rest
    obtain ⟨more,entries⟩ := rest
    obtain ⟨v,push,eq⟩ := RustM2.push x.ids i (by omega)
    have outside : i ∉ x.ids.val := fun mem => new.mp rfl ⟨(),h.known i mem⟩
    simp only [uncurry_apply_pair,↓reduceIte,push,bind_ok]
    refine returns rfl ⟨⟨keys,?_,?_,?_,?_⟩,?_⟩
    · simp [more,eq,h.count]
    · simp only [eq,List.mem_append,List.mem_singleton]
      rintro a (hit|rfl)
      · exact h.low a hit
      · exact low
    · simp only [eq]
      exact List.nodup_append.mpr ⟨h.once,by simp,by
        rintro a mem c hit rfl
        rw [List.mem_singleton] at hit
        exact outside (hit ▸ mem)⟩
    · simp only [eq,List.mem_append,List.mem_singleton]
      rintro a (hit|rfl)
      · exact (entries ..).mpr (.inl (h.known a hit))
      · exact (entries ..).mpr (.inr ⟨rfl,rfl,by trivial⟩)
    · simp [eq]

theorem runtime_runs (x : «structure».agreement.Set) (o : Option graph.Instance) :
    «structure».agreement.Set.runtime_from x o ⦃ _b z => z.ids = x.ids ∧ z.seen = x.seen ⦄ := by
  unfold «structure».agreement.Set.runtime_from
  split
  · cases x.inferred_only with
    | none => ends ⟨rfl,rfl⟩
    | some old =>
      refine via (fun _ : Bool => True) ?_ (fun b _ => ?_)
      · cases o with
        | none => ends trivial
        | some id =>
          dsimp only
          split <;> exact returns rfl trivial
      · cases b <;> ends ⟨rfl,rfl⟩
  · ends ⟨rfl,rfl⟩

private theorem include_loop (few : b < Usize.max) : ∀ (xs : List graph.Instance)
    (it : Iter graph.Instance) (x : «structure».agreement.Set), Rest it xs → (∀ i ∈ xs, i.val < b) → Fits b x →
    «structure».agreement.Set.include_loop it x ⦃ z => Fits b z ∧ z.ids.val.length ≤ x.ids.val.length + xs.length ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it x pending _ h
    rw [«structure».agreement.Set.include_loop.eq_def,exhausted pending,bind_ok]
    exact returns rfl ⟨h,le_rfl⟩
  | cons i xs ih =>
    intro it x pending low h
    obtain ⟨next,get,later⟩ := RustM2.more pending
    rw [«structure».agreement.Set.include_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    step with join_runs h few (low i (by simp)) as ⟨z,ok,size⟩
    obtain ⟨u,run,fits,more⟩ := finishes (ih next z later (fun i hit => low i (by simp [hit])) ok)
    exact returns run ⟨fits,by simp only [List.length_cons]; omega⟩

theorem include_runs (h : Fits b x) (o : Fits b y) (few : b < Usize.max) :
    «structure».agreement.Set.include x y ⦃ _b z => Fits b z ∧
      z.ids.val.length ≤ x.ids.val.length + y.ids.val.length ⦄ := by
  unfold «structure».agreement.Set.include
  refine via (fun p : «structure».agreement.Set × Bool => p.1.ids = x.ids ∧ p.1.seen = x.seen) ?_ (fun p same => ?_)
  · split
    · step with runtime_runs as ⟨b,z,ids,seen⟩
      split
      · ends ⟨ids,seen⟩
      · refine via (fun _ : Bool => True) ?_ (fun _ _ => ?_)
        · split <;> ends trivial
        · ends ⟨ids,seen⟩
    · refine via (fun _ : Bool => True) ?_ (fun _ _ => ?_)
      · split <;> ends trivial
      · ends ⟨rfl,rfl⟩
  · obtain ⟨p,flag⟩ := p
    obtain ⟨ids,seen⟩ := same
    simp only [uncurry_apply_pair]
    step with iter_runs as ⟨it,rest⟩
    step with include_loop few _ _ _ rest o.low
      (h.same (y := {p with failure := (p.failure || y.failure)}) ids seen) as ⟨z,fits,size⟩
    have size : z.ids.val.length ≤ x.ids.val.length + y.ids.val.length := by
      rw [← ids]
      exact size
    split <;> ends ⟨fits,size⟩

private theorem provided_loop (q : Ground g s d) (few : g.bodies.val.length < Usize.max) :
    ∀ (xs : List graph.Member) (it : Iter graph.Member) (x : «structure».agreement.Set), Rest it xs →
    (∀ m ∈ xs, m.val < g.members.val.length) → Fits g.bodies.val.length x →
    «structure».agreement.Set.provided_loop it x g ⦃ z => Fits g.bodies.val.length z ∧
      z.ids.val.length ≤ x.ids.val.length + xs.length ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it x pending _ h
    rw [«structure».agreement.Set.provided_loop.eq_def,exhausted pending,bind_ok]
    exact returns rfl ⟨h,le_rfl⟩
  | cons m xs ih =>
    intro it x pending low h
    obtain ⟨next,get,later⟩ := RustM2.more pending
    rw [«structure».agreement.Set.provided_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    step with property_runs q (low m (by simp)) as ⟨p,inside⟩
    step with join_runs h few inside as ⟨z,ok,size⟩
    obtain ⟨u,run,fits,more⟩ := finishes (ih next z later (fun i hit => low i (by simp [hit])) ok)
    exact returns run ⟨fits,by simp only [List.length_cons]; omega⟩

theorem provided_runs (q : Ground g s d) (few : g.bodies.val.length < Usize.max)
    (h : Fits g.bodies.val.length x) (v : Slice graph.Member)
    (low : ∀ m ∈ v.val, m.val < g.members.val.length) :
    «structure».agreement.Set.provided x g v ⦃ z => Fits g.bodies.val.length z ∧
      z.ids.val.length ≤ x.ids.val.length + v.val.length ⦄ := by
  unfold «structure».agreement.Set.provided
  refine via (fun z : «structure».agreement.Set => z.ids = x.ids ∧ z.seen = x.seen) ?_ (fun z same => ?_)
  · split <;> ends ⟨rfl,rfl⟩
  obtain ⟨ids,seen⟩ := same
  have start : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter v =
      .ok ⟨v,0⟩ := rfl
  rw [start,bind_ok]
  obtain ⟨u,run,fits,size⟩ := finishes (provided_loop q few v.val _ z (rest_start v) low
    (h.same ids seen))
  exact returns run ⟨fits,by rwa [ids] at size⟩

/-- The waits of a log, with `k` bodies still to come. Granted reads and `n`
free heads cover all of them. -/
structure Owed (g : graph.Graph) (a n : Nat) (c : Changes) (k : Nat) : Prop where
  allowance : c.allowance.val = a
  low : ∀ d ∈ c.dependencies.val, d.val < g.bodies.val.length
  paid : c.dependencies.val.length + k ≤ min c.reads.val a + n

variable {a n k : Nat} {c : Changes}

theorem Owed.fewer {j : Nat} (h : Owed g a n c k) (le : j ≤ k) : Owed g a n c j := by
  have := h.paid
  exact ⟨h.allowance,h.low,by omega⟩

/-- Every free head admits one more body. -/
theorem Owed.free (h : Owed g a n c k) (j : Nat) : Owed g a (n+j) c (k+j) := by
  have := h.paid
  exact ⟨h.allowance,h.low,by omega⟩

theorem Owed.wider {m : Nat} (h : Owed g a n c k) (le : n ≤ m) : Owed g a m c k := by
  have := h.paid
  exact ⟨h.allowance,h.low,by omega⟩

theorem Owed.start (left : Usize) : Changes.new left ⦃ c => Owed g left.val 0 c 0 ∧
    c.reads = 0#usize ⦄ :=
  returns rfl ⟨⟨rfl,by simp,by simp⟩,rfl⟩

theorem hold_runs (h : Owed g a n c (k+1)) (tight : a + n ≤ Usize.max)
    (low : i.val < g.bodies.val.length) :
    Changes.wait c i ⦃ z => Owed g a n z k ∧ z.reads = c.reads ⦄ := by
  have paid := h.paid
  obtain ⟨v,push,eq⟩ := RustM2.push c.dependencies i (by omega)
  refine returns (x := {c with dependencies := v})
    (by simp only [Changes.wait,push,bind_ok]) ⟨⟨h.allowance,?_,?_⟩,rfl⟩
  · simp only [eq,List.mem_append,List.mem_singleton]
    rintro x (hit|rfl)
    · exact h.low x hit
    · exact low
  · simp only [eq,List.length_append,List.length_singleton]
    omega

/-- A granted request pays for as many bodies as it names. -/
theorem reserve_runs (h : Owed g a n c k) (tight : a < Usize.max) (m : Usize) :
    Changes.reserve c m ⦃ b z => Owed g a n z k ∧ c.reads.val ≤ z.reads.val ∧
      (b = true → Owed g a n z (k + m.val) ∧ c.reads.val + m.val ≤ z.reads.val ∧
        z.reads.val ≤ a) ⦄ := by
  have paid := h.paid
  have sum := Structural.saturated c.reads m
  have small : c.reads.val ≤ Usize.max := by scalar_tac
  refine returns (x := (decide (core.num.Usize.saturating_add c.reads m ≤ c.allowance),
      {c with reads := core.num.Usize.saturating_add c.reads m}))
    (by simp only [Changes.reserve,«structure».solve.Changes.within,lift,bind_ok])
    ⟨⟨h.allowance,h.low,?_⟩,?_,?_⟩
  · dsimp only
    omega
  · dsimp only
    omega
  · intro yes
    have yes : (core.num.Usize.saturating_add c.reads m).val ≤ c.allowance.val :=
      of_decide_eq_true yes
    have allow := h.allowance
    refine ⟨⟨h.allowance,h.low,?_⟩,?_,?_⟩ <;> dsimp only <;> omega

/-- One more than a length, unless the sum is saturated. -/
theorem one_more (m : Usize) : (core.num.Usize.saturating_add m 1#usize).val =
    min Usize.max (m.val + 1) := by
  rw [Structural.saturated]
  rfl

end RustM4.Configured.SourceReachedSettlement.Agreed
