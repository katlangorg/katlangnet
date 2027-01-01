import Proofs.M4.SourceSheetSignatureCostDetector

/-! Installation of the detected and rewritten addresses, from the end of
the occurrence vector to its beginning. Keep the membership evidence
for the body row even when other visits overwrite an entry. -/

namespace RustM4.Sheet.SourceSheetSignatureCost

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution

open Configured.SourceLocating (replaced_entry)
open Configured.SourceScheduledRewriting (place_edit)

variable {o : Opening} {a : Settled o} {g h : graph.Graph} {m u : overlay.Map}
  {P Q : graph.Node → Prop}

private theorem Copies.weaken (prior : Copies a P m g) (sub : ∀ i, Q i → P i) : Copies a Q m g := by
  refine ⟨prior.graph,fun i x get => ?_⟩
  obtain ⟨_,hit,eq,keep,done⟩ := prior.place _ _ get
  exact ⟨_,hit,eq,keep,fun mem => done (sub i mem)⟩

private theorem install {n z t p} (prior : Copies a P m g) (step : Change a m g n z t h)
    (now : t.places.val[n.val]? = some p)
    (write : u.places.val = t.places.val.set n.val {p with detected := z, rewritten := z}) :
    Copies a (fun i => i = n ∨ P i) u h := by
  have mid := prior.later step.graph step.steady
  refine ⟨mid.graph,fun i e get => ?_⟩
  rw [write]
  by_cases same : n.val = i.val
  · have eq : n = i := UScalar.eq_of_val_eq same
    subst i
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp now).1]
    exact ⟨_,rfl,rfl,step.keep,fun _ => step.formal⟩
  rw [List.getElem?_set_ne same]
  obtain ⟨_,hit,eq,keep,done⟩ := mid.place i e get
  exact ⟨_,hit,eq,keep,fun mem => done (mem.resolve_left (by rintro rfl; exact same rfl))⟩

private theorem visits {k} (vs : alloc.vec.Vec graph.Node)
    (used : ∀ n ∈ vs.val, Tame o.l.program k n) (i : Nat) (w : Usize)
    (count : w.val = i) (prior : Copies a P m g)
    (run : overlay.Map.level_loop0 m g a.f a.u vs w = .ok (u,h)) :
    Copies a (fun n => (∃ j, j < i ∧ vs.val[j]? = some n) ∨ P n) u h := by
  induction i generalizing w m g P with
  | zero =>
    rw [overlay.Map.level_loop0.eq_def,ite_eq_right (by scalar_tac)] at run
    cases Result.ok_injective run
    exact prior.weaken (by simp)
  | succ i ih =>
    rw [overlay.Map.level_loop0.eq_def,ite_eq_left (by scalar_tac)] at run
    have less : (core.num.Usize.saturating_sub w 1#usize).val = i := by
      rw [RustM3.sub_val]
      simp [count]
    simp only [lift,bind_ok,fetch,deref_val,less] at run
    cases read : vs.val[i]? with
    | none =>
      rw [read] at run
      apply (ih _ less prior run).weaken
      rintro n (⟨j,lt,hit⟩ | rest)
      · have ne : j ≠ i := by rintro rfl; rw [read] at hit; cases hit
        exact .inl ⟨j,by omega,hit⟩
      exact .inr rest
    | some n =>
      rw [read] at run
      dsimp only at run
      have here := used n (List.mem_of_getElem? read)
      have old : ∃ e, o.l.program.nodes.val[n.val]? = some e := by
        cases here with
        | leaf get _ | call get _ _ _ _ | spread get _ _ => exact ⟨_,get⟩
      obtain ⟨⟨new,t,g1⟩,one,run⟩ := returned run
      have step := detector prior here one
      simp only [uncurry_apply_pair] at run
      obtain ⟨opt,_,run⟩ := returned run
      obtain ⟨⟨m2,z⟩,pick,last⟩ := returned run
      have same : m2.places = t.places ∧ z = new := by
        cases opt with
        | none =>
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective pick)
          exact ⟨rfl,rfl⟩
        | some _ =>
          obtain ⟨⟨_,_⟩,_,pick⟩ := returned pick
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective pick)
          exact ⟨rfl,rfl⟩
      obtain ⟨places,rfl⟩ := same
      simp only [alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,place_edit,places] at last
      obtain ⟨e,get⟩ := old
      obtain ⟨q,now,_⟩ := (prior.later step.graph step.steady).place _ _ get
      rw [now] at last
      simp only [bind_ok] at last
      obtain ⟨u2,put,last⟩ := returned last
      obtain ⟨q',at_,write⟩ := replaced_entry put
      have inner := (List.getElem?_eq_some_iff.mp now).choose
      change (RustM3.write t.places n {q with detected := z}).val[n.val]? = some q' at at_
      change u2.places.val =
        (RustM3.write t.places n {q with detected := z}).val.set n.val _ at write
      rw [RustM3.write_val,List.getElem?_set_self inner] at at_
      cases Option.some.inj at_
      rw [RustM3.write_val,List.set_set] at write
      apply (ih _ less (install prior step now write) last).weaken
      rintro x (⟨j,lt,hit⟩ | rest)
      · by_cases eq : j = i
        · subst j
          exact .inr (.inl (Option.some.inj (hit.symm.trans read)))
        exact .inl ⟨j,by omega,hit⟩
      exact .inr (.inr rest)

theorem level {i} (room : Share o a.a 2) (prior : Copies a P m g)
    (run : overlay.Map.level m g a.f a.u i = .ok (u,h)) :
    ∃ l, scope.Scopes.level a.u i = .ok l ∧
      Copies a (fun n => n ∈ l.occurrences.val ∨ P n) u h := by
  obtain ⟨l,_,get,loop,tail⟩ := levelTail room run
  have used := a.order.2.2.2.2.nodes l
    (List.mem_of_getElem? (Configured.SourceAnswering.level_iff.mp get))
  have done := visits _ used _ _ (alloc.vec.Vec.len_val _) prior loop
  refine ⟨l,get,(done.later tail (.refl _)).weaken ?_⟩
  rintro n (hit|ok)
  · obtain ⟨j,lt,eq⟩ := List.mem_iff_getElem.mp hit
    exact .inl ⟨j,lt,by rw [List.getElem?_eq_getElem lt,eq]⟩
  exact .inr ok

end RustM4.Sheet.SourceSheetSignatureCost
