import Proofs.M4.Masks

/-! G6 under projection of the set of challenges. Even if a removed
guard affects only downstream readers, withdrawing it along with other
guards can change which link refutes the challenge. Preserve the verdict
of the whole row, including the priority of a failed challenge over an
undecided one. No linear order or distinctness of the keys is needed. -/

namespace RustM4.Support.Project

open KatLang.SignatureCompletion

variable {xs w : List Nat} {keep : Nat → Bool}

theorem restore (h : w ∈ subsetsOf (xs.filter keep)) : w ∈ subsetsOf xs := by
  induction xs generalizing w with
  | nil => exact h
  | cons k ks ih =>
    rw [subsetsOf,List.mem_append]
    rw [List.filter_cons] at h
    split at h
    · rw [subsetsOf,List.mem_append] at h
      rcases h with left | right
      · exact .inl (ih left)
      obtain ⟨z,mem,rfl⟩ := List.mem_map.mp right
      exact .inr (List.mem_map.mpr ⟨z,ih mem,rfl⟩)
    exact .inl (ih h)

theorem shrink (h : w ∈ subsetsOf xs) :
    w.filter keep ∈ subsetsOf (xs.filter keep) := by
  induction xs generalizing w with
  | nil => simp [subsetsOf] at h; simp [h,subsetsOf]
  | cons k ks ih =>
    rw [subsetsOf,List.mem_append] at h
    rw [List.filter_cons]
    split
    next yes =>
      rw [subsetsOf,List.mem_append]
      rcases h with old | new
      · exact .inl (ih old)
      obtain ⟨z,mem,rfl⟩ := List.mem_map.mp new
      exact .inr (List.mem_map.mpr ⟨_,ih mem,by simp [yes]⟩)
    next no =>
      rcases h with old | new
      · exact ih old
      obtain ⟨z,mem,rfl⟩ := List.mem_map.mp new
      simpa [no] using ih mem

def Witness (r : List Nat → Nat → Cell) (ks : List Nat) (answer : Option Bool) : Prop :=
  ∃ z ∈ subsetsOf ks, z ≠ [] ∧ refutedWithout (r z) z = answer

theorem include_witness {r : List Nat → Nat → Cell} {answer : Option Bool}
    (h : Witness r (xs.filter keep) answer) : Witness r xs answer := by
  obtain ⟨z,mem,ne,ok⟩ := h
  exact ⟨z,restore mem,ne,ok⟩

/-- A non-refuted challenge must retain a link. If the projection drops
its last undecided link it becomes an outright failure. Such a failure
already occurs in the full search, by inclusion. -/
theorem project {r : List Nat → Nat → Cell} {answer : Option Bool}
    (active : ∀ k ∈ xs, stillCalculation (r []) k = true)
    (fixed : ∀ z ∈ subsetsOf xs, ∀ k ∈ z, r z k = r (z.filter keep) k)
    (h : Witness r xs answer) (notTrue : answer ≠ some true) :
    Witness r (xs.filter keep) (some false) ∨
      (answer = none ∧ Witness r (xs.filter keep) none) := by
  obtain ⟨z,mem,ne,ok⟩ := h
  unfold refutedWithout at ok
  split at ok
  · exact False.elim (notTrue ok.symm)
  next notStill =>
    have off := List.any_eq_false.mp (Bool.eq_false_iff.mpr notStill)
    have same := fixed z mem
    have nonempty : z.filter keep ≠ [] := by
      intro empty
      obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil z ne
      have yes := active k (from_subset mem hk)
      have eq := same k hk
      rw [empty] at eq
      have no := off k hk
      simp only [stillCalculation,eq] at no
      exact no yes
    have silent : (z.filter keep).any (stillCalculation (r (z.filter keep))) = false := by
      rw [List.any_eq_false]
      intro k hk
      have orig := (List.mem_filter.mp hk).1
      simpa only [stillCalculation,same k orig] using off k orig
    by_cases unk : (z.filter keep).any (undecidedLink (r (z.filter keep))) = true
    · right
      refine ⟨?_,z.filter keep,shrink mem,nonempty,by simp [refutedWithout,silent,unk]⟩
      obtain ⟨k,hk,under⟩ := List.any_eq_true.mp unk
      have orig := (List.mem_filter.mp hk).1
      have old : z.any (undecidedLink (r z)) = true := by
        exact List.any_eq_true.mpr ⟨k,orig,by simpa only [undecidedLink,same k orig] using under⟩
      simpa [old] using ok.symm
    exact .inl ⟨z.filter keep,shrink mem,nonempty,by simp [refutedWithout,silent,unk]⟩

def cells (s : System) (fuel : Nat) (a : Nat → Bool) (z : List Nat) :=
  (evalVector s (fun k => a k && !classOf z k) fuel).get

open scoped Classical in
theorem verdict (s : System) (fuel : Nat) (ks : List Nat) (a : Nat → Bool)
    (total : ∀ z ∈ subsetsOf (ks.filter a), z ≠ [] → noVerdict s (cells s fuel a z) = false) :
    groundednessOf s fuel ks a =
      if Witness (cells s fuel a) (ks.filter a) (some false) then .ungrounded
      else if Witness (cells s fuel a) (ks.filter a) none then .undetermined else .grounded := by
  classical
  let tests := (subsetsOf (ks.filter a)).filter fun z => !z.isEmpty
  let readings := tests.map fun z => (z,evalVector s (fun k => a k && !classOf z k) fuel)
  have complete : readings.any (fun x => noVerdict s x.2.get) = false := by
    rw [List.any_eq_false]
    intro pair mem
    obtain ⟨z,h,rfl⟩ := List.mem_map.mp mem
    simp [tests] at h
    simpa [cells] using total z h.1 h.2
  have found (answer : Option Bool) :
      ((readings.map fun x => refutedWithout x.2.get x.1).contains answer) = true ↔
        Witness (cells s fuel a) (ks.filter a) answer := by
    simp [readings,tests,Witness,cells]
  unfold groundednessOf
  change (if readings.any (fun x => noVerdict s x.2.get) then Groundedness.noVerdict
    else if (readings.map fun x => refutedWithout x.2.get x.1).contains (some false) then .ungrounded
    else if (readings.map fun x => refutedWithout x.2.get x.1).contains none then .undetermined
    else .grounded) = _
  simp only [complete,found,Bool.false_eq_true,↓reduceIte]

/-- Only links withdrawn by the challenge must keep their answers.
Other cells may change. The caller must establish termination for every
challenge of the full row and consistency of its positive links. -/
theorem groundedness (s : System) (fuel : Nat) (ks : List Nat) (a keep : Nat → Bool)
    (total : ∀ z ∈ subsetsOf (ks.filter a), z ≠ [] → noVerdict s (cells s fuel a z) = false)
    (active : ∀ k ∈ ks.filter a, stillCalculation (cells s fuel a []) k = true)
    (fixed : ∀ z ∈ subsetsOf (ks.filter a), ∀ k ∈ z,
      cells s fuel a z k = cells s fuel a (z.filter keep) k) :
    groundednessOf s fuel ks a = groundednessOf s fuel (ks.filter keep) a := by
  classical
  have exchange : (ks.filter keep).filter a = (ks.filter a).filter keep := by
    simp [List.filter_filter,Bool.and_comm]
  have sub : ∀ z ∈ subsetsOf ((ks.filter keep).filter a), z ≠ [] →
      noVerdict s (cells s fuel a z) = false := by
    rw [exchange]
    exact fun z mem => total z (restore mem)
  rw [verdict s fuel ks a total,verdict s fuel _ a sub,exchange]
  by_cases bad : Witness (cells s fuel a) ((ks.filter a).filter keep) (some false)
  · rw [ite_eq_left (include_witness bad),ite_eq_left bad]
  have good : ¬ Witness (cells s fuel a) (ks.filter a) (some false) := by
    intro witness
    rcases project active fixed witness (by decide) with failed | ⟨impossible,_⟩
    · exact bad failed
    contradiction
  have unknown : Witness (cells s fuel a) (ks.filter a) none ↔
      Witness (cells s fuel a) ((ks.filter a).filter keep) none := by
    refine ⟨fun h => ?_,include_witness⟩
    exact ((project active fixed h (by decide)).resolve_left bad).2
  simp only [good,bad,unknown,↓reduceIte]

end RustM4.Support.Project
