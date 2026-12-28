import Proofs.M4.ExposureWitness

namespace RustM4.Access.Judgment.Witness

open Aeneas.Std katlang_kernel KatLang KatLang.NavigationSourceDomain

variable {codes : Map} {i : Slot} {n : Need}

theorem instance_empty (codes : Map) (i : Slot) (n : Need) : ¬ reported (one codes) plain i n := by
  have observed : memberExposures plain = [⟨["#",propertySegment "B"],.exported,none⟩] := by rfl
  simp [reported,one,observed,List.zipIdx_cons,cites]

theorem instance_seen : reported (one codes) marked i n ↔ i = 1#usize ∧ n = binding := by
  have observed : memberExposures marked =
      [⟨["#",propertySegment "B"],.localCapturedAncestorParams ["p"],some [("p",some 0)]⟩] := by rfl
  cases n with
  | mk a b =>
    by_cases id : b = 0#usize <;> by_cases key : a = 7#usize <;>
      simp [reported,one,observed,List.zipIdx_cons,cites,pathsAt,distance,binding,id,key]
    · exact eq_comm
    · intro _ h
      exact id (UScalar.eq_of_val_eq h)


theorem casesAt (codes : Map) (i : Slot) (p : Port)
    (read : (one codes).network.ports[i.val]? = some p) :
    (i = 0#usize ∧ p = top) ∨ (i = 1#usize ∧ p = params) := by
  have lt := (List.getElem?_eq_some_iff.mp read).choose
  change i.val < [top,params].length at lt
  simp at lt
  have z : i = 0#usize ∨ i = 1#usize := by simp [RustM2.eqval];omega
  rcases z with rfl|rfl <;> simp [one] at read ⊢ <;> simp [read]

theorem seeds : Holds (one codes).network.ports i n ↔ i = 1#usize ∧ n = binding := by
  constructor
  · rintro ⟨p,hit,mem⟩
    rcases casesAt codes i p hit with ⟨_,rfl⟩|⟨rfl,rfl⟩
    · simp [top] at mem
    exact ⟨rfl,by simpa [params] using mem⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨params,by simp [one],by simp [params]⟩

theorem isolated {j} (edge : Reads (one codes).network i j) : False := by
  obtain ⟨p,atI,member⟩ := edge
  rcases casesAt codes i p atI with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [top,params] at member

theorem signal (a : Facts) :
    advanceRound (one codes) a i n ↔ i = 1#usize ∧ n = binding := by
  constructor
  · rintro ⟨_,step⟩
    cases step with
    | start seed => exact seeds.mp seed
    | read _ edge _ => exact (isolated edge).elim
    | via _ _ edge _ => exact (isolated edge).elim
  rintro ⟨rfl,rfl⟩
  exact ⟨by simp [exposed,one],.start (seeds.mpr ⟨rfl,rfl⟩)⟩

theorem basis (codes : Map) : Basis (one codes) [] shape plain := by
  have settled : ∀ e, shape e → installed [] e = (marked,true) := by
    rintro e (rfl|rfl)
    · exact first
    exact second
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,.inl rfl,instance_empty codes,?_,?_,?_⟩
  · intro e h
    refine ⟨by simp [one],?_⟩
    rcases h with rfl|rfl
    · exact .cons ⟨rfl,rfl⟩ .nil
    refine .cons ⟨rfl,?_,?_,?_,?_⟩ .nil
    · exact List.cons_ne_nil _ _
    · exact List.nodup_singleton _
    · rfl
    rintro o mem
    have eq : o = ("p",some 0) := List.mem_singleton.mp mem
    exact ⟨binding,List.mem_singleton_self _,0,eq,rfl⟩
  · intro e h
    rw [settled e h]
  · intro e h
    rw [settled e h]
    exact .inr rfl
  · intro e h i n
    rw [settled e h]
    exact instance_seen.trans (signal _).symm
  · intro e h inc
    rw [settled e h] at inc ⊢
    rcases h with rfl|rfl
    · have reached := inc 1#usize binding (instance_seen.mpr ⟨rfl,rfl⟩)
      exact (instance_empty _ _ _ reached).elim
    exact stable
  · intro e h same
    rw [settled e h] at same
    rcases h with rfl|rfl
    · cases different.symm.trans same
    exact checked
  · intro e h same
    rw [settled e h] at same ⊢
    rcases h with rfl|rfl
    · cases different.symm.trans same
    exact fun _ _ h => h
  · decide +kernel
  · change 1 ≤ (sizeExpr plain).1
    decide +kernel
  · change 1 ≤ (sizeExpr plain).2 + 0 + 1
    omega
  · intro i n h
    obtain ⟨_,rfl⟩ := seeds.mp h
    exact List.mem_singleton_self _

theorem attained (codes : Map) :
    ∃ c r, deriveExposure plain [] = .complete c r ∧ Faithful (one codes) c ∧
      reported (one codes) c 1#usize binding := by
  have law : Basis (one codes) (exposurePrelude []) shape (eraseExposure plain) := basis codes
  obtain ⟨c,r,complete,equivalent,_⟩ := derive law
  exact ⟨c,r,complete,equivalent,(equivalent.2 _ _).mpr
    ⟨by simp [one,exposed],.seed (seeds.mpr ⟨rfl,rfl⟩)⟩⟩

end RustM4.Access.Judgment.Witness
