import Proofs.M4.SourceSealingSurvey

/-! Where the list of a demand comes from. Only sealing writes a demand, and it takes the list from a
signature or from an answer. This holds for every run that returns, so no state is needed. -/

namespace RustM4.Configured.SourceSealing

open Aeneas Aeneas.Std Result katlang_kernel Access.Root RustM2 Runs

variable {g : graph.Graph} {c d e : signature.Selection} {m u : budget.Meter}

/-- The external list of a signature, or the list of an answer. -/
private def Offered (c : signature.Selection) (p : graph.Patterns) : Prop :=
  .Known (.External p) ∈ c.system.signatures.val ∨ ∃ a, some a ∈ c.answers.val ∧ p = a.patterns

/-- Every demand is an older one, or its list was offered. -/
private structure Demanding (c d : signature.Selection) : Prop where
  signatures : d.system.signatures = c.system.signatures
  answers : d.answers = c.answers
  uses : ∀ x ∈ d.system.uses.val, ∀ q, x.demand = some q →
    (∃ z ∈ c.system.uses.val, z.demand = some q) ∨ Offered c q.patterns

private theorem Demanding.same (signatures : d.system.signatures = c.system.signatures)
    (answers : d.answers = c.answers) (uses : d.system.uses = c.system.uses) : Demanding c d :=
  ⟨signatures,answers,fun x h _ eq => .inl ⟨x,uses ▸ h,eq⟩⟩

private theorem Demanding.trans (a : Demanding c d) (b : Demanding d e) : Demanding c e := by
  refine ⟨b.1.trans a.1,b.2.trans a.2,fun x h q eq => ?_⟩
  rcases b.3 x h q eq with ⟨z,hz,eq⟩ | offered
  · exact a.3 z hz q eq
  · refine .inr ?_
    unfold Offered at offered ⊢
    rw [← a.1,← a.2]
    exact offered

private instance : Chained Demanding := ⟨Demanding.trans⟩

private theorem contract_ran {i : graph.Instance} {p : graph.Patterns}
    (run : signature.seal.Selection.contract c i = .ok (some p)) : Offered c p := by
  unfold signature.seal.Selection.contract at run
  obtain ⟨x,ask,run⟩ := returned run
  have mem : x ∈ c.system.signatures.val := by
    simp only [signature.System.signature,fetch,deref_val,bind_ok] at ask
    cases read : c.system.signatures.val[i.val]? with
    | none => simp [read] at ask
    | some v =>
      rw [read] at ask
      cases Result.ok_injective ask
      exact List.mem_of_getElem? read
  cases x with
  | Known target =>
    cases target with
    | Equation k =>
      obtain ⟨o,ask,run⟩ := returned run
      cases o with
      | none => simp at run
      | some a =>
        have same : a.patterns = p := Option.some.inj (Result.ok_injective run)
        refine .inr ⟨a,?_,same.symm⟩
        simp only [signature.Selection.answer,fetch,deref_val,bind_ok] at ask
        cases read : c.answers.val[k.val]? with
        | none => simp [read] at ask
        | some v =>
          rw [read] at ask
          have same := Result.ok_injective ask
          exact same ▸ List.mem_of_getElem? read
    | External ps =>
      have same : ps = p := Option.some.inj (Result.ok_injective run)
      exact .inl (same ▸ mem)
  | Family _ => simp at run
  | Absent => simp at run

private theorem demand_ran {n : graph.Node} {o : Option signature.seal.Demand}
    (run : signature.seal.Selection.demand c g n = .ok o) : ∀ q, o = some q → Offered c q.patterns := by
  have stop : ∀ {o : Option signature.seal.Demand}, (.ok none : Result (Option signature.seal.Demand)) = .ok o →
      ∀ q, o = some q → Offered c q.patterns := by
    intro o run q eq
    cases Result.ok_injective run
    cases eq
  unfold signature.seal.Selection.demand at run
  obtain ⟨here,_,run⟩ := returned run
  obtain ⟨b,_,run⟩ := returned run
  split at run
  · split at run
    · exact stop run
    · obtain ⟨l,ask,run⟩ := returned run
      cases l with
      | none => exact stop run
      | some p =>
        obtain ⟨b,_,run⟩ := returned run
        split at run
        · cases Result.ok_injective run
          rintro q ⟨⟩
          exact contract_ran ask
        · exact stop run
  · exact stop run

private theorem uses_loop_demanding (g) : ∀ c i,
    Tells Demanding c (signature.seal.Selection.seal_uses_loop c g i) := by
  apply signature.seal.Selection.seal_uses_loop.fixpoint_induct g
    (motive := fun loop => ∀ c i, Tells Demanding c (loop c i))
  · frame_admissible
  · intro loop ih c i
    dsimp only
    split
    · intro v run
      obtain ⟨o,ask,run⟩ := returned run
      obtain ⟨⟨u,back⟩,find,run⟩ := returned run
      obtain ⟨j,_,run⟩ := returned run
      obtain ⟨read,rfl⟩ := at_ran find
      have rest := ih _ _ v run
      dsimp only at rest
      refine Demanding.trans ?_ rest
      refine ⟨rfl,rfl,fun x h q eq => ?_⟩
      rw [RustM3.write_val] at h
      rcases List.mem_or_eq_of_mem_set h with old | rfl
      · exact .inl ⟨x,old,eq⟩
      · exact .inr (demand_ran ask q eq)
    · apply finished
      exact .same rfl rfl rfl

private theorem uses_demanding (c g i) : Tells Demanding c (signature.seal.Selection.seal_uses c g i) := by
  intro v run
  unfold signature.seal.Selection.seal_uses at run
  obtain ⟨x,go,last⟩ := returned run
  cases Result.ok_injective last
  exact uses_loop_demanding _ _ _ x go

private theorem seal_loop_demanding (b s i t i1 v1 v2 v3 v4 i2 i3 o g l) : ∀ v m j,
    Tells Demanding ⟨b,s,v,i,t,i1,v1,v2,v3,v4,i2,i3,o⟩
      (signature.seal.Selection.seal_loop b s v i t i1 v1 v2 v3 v4 i2 i3 o g l m j) := by
  apply signature.seal.Selection.seal_loop.fixpoint_induct b s i t i1 v1 v2 v3 v4 i2 i3 o g l
    (motive := fun loop => ∀ v m j, Tells Demanding ⟨b,s,v,i,t,i1,v1,v2,v3,v4,i2,i3,o⟩ (loop v m j))
  · frame_admissible
  · intro loop ih v m j
    have later : ∀ v' m j, Tells Demanding ⟨b,s,v,i,t,i1,v1,v2,v3,v4,i2,i3,o⟩ (loop v' m j) := fun v' m j =>
      moved (d := ⟨b,s,v',i,t,i1,v1,v2,v3,v4,i2,i3,o⟩) (.same rfl rfl rfl) (ih _ _ _)
    dsimp only
    repeat' first
      | apply later
      | apply uses_demanding
      | (apply finished; exact .same rfl rfl rfl)
      | run_step

private theorem seal_demanding (c g s m) : Tells Demanding c (signature.seal.Selection.seal c g s m) := by
  unfold signature.seal.Selection.seal
  dsimp only
  split
  · apply finished
    exact .same rfl rfl rfl
  · exact seal_loop_demanding _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem Flagged.demanding (h : Flagged c d) : Demanding c d := by
  refine ⟨by rw [h.1],by rw [h.1],fun x mem q eq => .inl ?_⟩
  have hit : {x with spread_requires_call := false} ∈ d.system.uses.val.map
      (fun u => ({u with spread_requires_call := false} : signature.Use)) := List.mem_map_of_mem mem
  rw [h.2] at hit
  obtain ⟨z,old,equal⟩ := List.mem_map.mp hit
  exact ⟨z,old,(congrArg signature.Use.demand equal).trans eq⟩

private theorem Rewalked.demanding (h : Rewalked g c d) : Demanding c d := by
  refine ⟨h.signatures,h.answers,fun x mem q eq => .inl ?_⟩
  obtain ⟨z,old,same,_⟩ := h.uses x mem
  exact ⟨z,old,same.symm.trans eq⟩

/-- The list of each demand after sealing. -/
theorem source_sealed_demands {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map}
    (run : sealing c g s f t m = .ok (d,u)) : ∀ x ∈ d.system.uses.val, ∀ q, x.demand = some q →
      (∃ z ∈ c.system.uses.val, z.demand = some q) ∨ .Known (.External q.patterns) ∈ c.system.signatures.val ∨
        ∃ a, some a ∈ c.answers.val ∧ q.patterns = a.patterns := by
  unfold sealing at run
  obtain ⟨⟨c1,m1⟩,one,run⟩ := returned run
  obtain ⟨⟨c2,m2⟩,two,run⟩ := returned run
  exact ((close_closed one).demanding.trans ((seal_demanding _ _ _ _ _ two : Demanding c1 c2).trans
    (marked_flags run).demanding)).uses

end RustM4.Configured.SourceSealing
