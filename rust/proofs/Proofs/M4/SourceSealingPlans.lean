import Proofs.M4.SourceSealingFlags

/-! Sealing gives each answer a plan, and it writes the demand of every use from the start of the
operation on. Every list comes from an equation, a signature or an answer, so it is stored. -/

namespace RustM4.Configured.SourceSealing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceChoosing SourceScheduledSettlement

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map}
  {R : graph.Node → Prop} {c : signature.Selection}

/-- The uses may change while their number and their callees stay stored. -/
theorem uses_good (h : Good g c) {us : alloc.vec.Vec signature.Use}
    (size : us.val.length = c.system.uses.val.length)
    (callees : ∀ u ∈ us.val, ∀ i, u.callee = some i → i.val < g.bodies.val.length) :
    Good g {c with system := {c.system with uses := us}} :=
  ⟨⟨size.trans h.system.uses,h.system.signatures,h.system.rows,h.system.known,callees,h.system.owners,
    h.system.reads⟩,h.answers,h.gates⟩

/-- Only a stored reference, callee and list can be demanded. -/
private theorem demand_runs (good : Good g c) {n : graph.Node} (low : n.val < g.nodes.val.length) :
    signature.seal.Selection.demand c g n ⦃ o => ∀ q, o = some q → Asked g q ⦄ := by
  unfold signature.seal.Selection.demand
  step with usage_fit good.system low as ⟨u,callee⟩
  step with value_good good as ⟨b⟩
  split
  · split
    · exact returns rfl (by simp)
    · rename_i i eq
      step with contract_good good (callee i eq) as ⟨o,list⟩
      split
      · exact returns rfl (by simp)
      · rename_i ps
        step with requires_low (list ps rfl) as ⟨b⟩
        split
        · exact returns rfl (fun _ eq' => by cases eq'; exact ⟨low,callee i eq,list ps rfl⟩)
        · exact returns rfl (by simp)
  · exact returns rfl (by simp)

private theorem uses_loop_runs : ∀ (k : Nat) (c : signature.Selection) (i : Usize),
    c.system.uses.val.length - i.val = k → Good g c → (∀ x ∈ c.system.uses.val, Neat g x) →
    signature.seal.Selection.seal_uses_loop c g i
      ⦃ z v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ y =>
        let d : signature.Selection := ⟨z,⟨v₁,v₂,v₃,v₄,v₅,v₆,v₇,v₈⟩,v₉,x₁,x₂,x₃,x₄,x₅,x₆,x₇,x₈,x₉,y⟩
        d = {c with system := {c.system with uses := d.system.uses}} ∧ Good g d ∧
          ∀ x ∈ d.system.uses.val, Neat g x ⦄ := by
  intro k
  induction k with
  | zero =>
    intro c i rest good neat
    rw [signature.seal.Selection.seal_uses_loop.eq_def]
    have out : ¬ i < alloc.vec.Vec.len c.system.uses := by scalar_tac
    dsimp only
    rw [ite_eq_right out]
    exact returns rfl ⟨rfl,good,neat⟩
  | succ k ih =>
    intro c i rest good neat
    rw [signature.seal.Selection.seal_uses_loop.eq_def]
    have less : i.val < c.system.uses.val.length := by omega
    have inside : i < alloc.vec.Vec.len c.system.uses := by scalar_tac
    dsimp only
    rw [ite_eq_left inside]
    obtain ⟨x,read⟩ : ∃ x, c.system.uses.val[i.val]? = some x := ⟨_,List.getElem?_eq_getElem less⟩
    have mem := List.mem_of_getElem? read
    step with demand_runs good (good.system.uses ▸ less) as ⟨o,asked⟩
    rw [at_known read,bind_ok]
    simp only [uncurry_apply_pair,lift,bind_ok]
    have next := follows i less c.system.uses.property
    have size : (RustM3.write c.system.uses i {x with demand := o}).val.length =
        c.system.uses.val.length := by simp [RustM3.write_val]
    have either : ∀ u ∈ (RustM3.write c.system.uses i {x with demand := o}).val,
        u ∈ c.system.uses.val ∨ u = {x with demand := o} := by
      intro u h
      exact List.mem_or_eq_of_mem_set (by simpa [RustM3.write_val] using h)
    refine WP.spec_mono (ih {c with system := {c.system with
      uses := RustM3.write c.system.uses i {x with demand := o}}} _ (by rw [next]; dsimp only; omega)
      (uses_good good size ?_) ?_) ?_
    · intro u h j eq
      rcases either u h with old | rfl
      · exact good.system.callees u old j eq
      · exact good.system.callees x mem j eq
    · intro u h
      rcases either u h with old | rfl
      · exact neat u old
      · exact ⟨(neat x mem).1,asked⟩
    · rintro ⟨z,v₁,v₂,v₃,v₄,v₅,v₆,v₇,v₈,v₉,x₁,x₂,x₃,x₄,x₅,x₆,x₇,x₈,x₉,y⟩ ⟨frame,good,neat⟩
      exact ⟨frame,good,neat⟩

/-- The demands of the uses from `start` on are written again. -/
private theorem seal_uses_runs (good : Good g c) (neat : ∀ x ∈ c.system.uses.val, Neat g x) (start : Usize) :
    signature.seal.Selection.seal_uses c g start ⦃ d =>
      d = {c with system := {c.system with uses := d.system.uses}} ∧ Good g d ∧
        ∀ x ∈ d.system.uses.val, Neat g x ⦄ := by
  unfold signature.seal.Selection.seal_uses
  refine via _ (uses_loop_runs _ c start rfl good neat) ?_
  rintro ⟨z,v₁,v₂,v₃,v₄,v₅,v₆,v₇,v₈,v₉,x₁,x₂,x₃,x₄,x₅,x₆,x₇,x₈,x₉,y⟩ h
  exact returns rfl h

/-- At most one demand for each read of the equation. -/
private theorem plan_loop_runs (good : Good g c) {e : signature.Equation}
    (reads : ∀ r ∈ e.reads.val, r.reference.val < g.nodes.val.length) :
    ∀ (k : Nat) (l : alloc.vec.Vec signature.seal.Demand) (u : scope.Index Unit) (j : Usize),
      e.reads.val.length - j.val = k → Aligned u → u.entries.val.length ≤ j.val → l.val.length ≤ j.val →
      (∀ q ∈ l.val, Asked g q) →
      signature.seal.Selection.plan_loop c.finished c.system c.plans c.forms c.bundles c.gates c.cycles
        c.answers c.refusals c.ranges c.rounds c.classifications c.interrupted g e l u j
        ⦃ p o => p = e.own ∧ ∀ q ∈ o.val, Asked g q ⦄ := by
  intro k
  induction k with
  | zero =>
    intro l u j rest table _ _ asked
    rw [signature.seal.Selection.plan_loop.eq_def]
    have out : e.reads.val[j.val]? = none := by rw [List.getElem?_eq_none_iff]; omega
    simp only [deref_val,fetch,out,bind_ok]
    exact returns rfl ⟨rfl,asked⟩
  | succ k ih =>
    intro l u j rest table few small asked
    rw [signature.seal.Selection.plan_loop.eq_def]
    have less : j.val < e.reads.val.length := by omega
    have top := e.reads.property
    obtain ⟨r,read⟩ : ∃ r, e.reads.val[j.val]? = some r := ⟨_,List.getElem?_eq_getElem less⟩
    have low := reads r (List.mem_of_getElem? read)
    have next := follows j less e.reads.property
    simp only [deref_val,fetch,read,bind_ok]
    refine via (fun _ => True) (by split <;> exact returns rfl trivial) ?_
    intro role _
    step with value_good good as ⟨b⟩
    refine via (fun p => Aligned p.2 ∧ p.2.entries.val.length ≤ j.val + 1 ∧ p.1.val.length ≤ j.val + 1 ∧
      ∀ q ∈ p.1.val, Asked g q) ?_ ?_
    · split
      · obtain ⟨fresh,v,put,table',_,grown⟩ := Ownership.insert table r.identity 0#usize () (by omega)
        rw [put,bind_ok]
        have size : v.entries.val.length ≤ j.val + 1 := by
          split at grown
          · rw [grown.1]; simp; omega
          · rw [grown]; omega
        simp only [uncurry_apply_pair]
        split
        · step with demand_runs good low as ⟨o,mine⟩
          split
          · ends ⟨table',size,Nat.le_succ_of_le small,asked⟩
          · rename_i q
            obtain ⟨w,push,eq⟩ := RustM2.push l q (by omega)
            rw [push,bind_ok]
            refine returns rfl ⟨table',size,by rw [eq]; simp; omega,?_⟩
            intro x h
            simp only [eq,List.mem_append,List.mem_singleton] at h
            rcases h with h | rfl
            · exact asked x h
            · exact mine x rfl
        · exact returns (x := (l,v)) rfl ⟨table',size,Nat.le_succ_of_le small,asked⟩
      · exact returns (x := (l,u)) rfl ⟨table,Nat.le_succ_of_le few,Nat.le_succ_of_le small,asked⟩
    · rintro ⟨l',u'⟩ ⟨table',few',small',asked'⟩
      simp only [uncurry_apply_pair,lift,bind_ok]
      exact ih l' u' _ (by rw [next]; omega) table' (by rw [next]; exact few') (by rw [next]; exact small') asked'

/-- The plan of one equation. -/
private theorem plan_runs (good : Good g c) {k : signature.Key} (low : k.val < c.system.equations.val.length)
    (ps : graph.Patterns) :
    signature.seal.Selection.plan c g k ps ⦃ x => x.parameters = ps ∧
      (∃ e, c.system.equations.val[k.val]? = some e ∧ x.own = e.own) ∧ ∀ q ∈ x.dependencies.val, Asked g q ⦄ := by
  unfold signature.seal.Selection.plan
  step with equation_fit good.system low as ⟨e,read,_,_,reads⟩
  obtain ⟨u,start,table,empty,_⟩ := Ownership.empty Unit
  rw [start,bind_ok]
  refine via _ (plan_loop_runs good (fun r h => (reads r h).1) _ (alloc.vec.Vec.new _) u 0#usize rfl table
    (by simp [empty]) (by simp) (by simp)) ?_
  rintro ⟨p,o⟩ ⟨own,asked⟩
  exact returns rfl ⟨rfl,⟨e,read,own⟩,asked⟩

private theorem seal_loop_runs (w : World g s f t R) : ∀ (k : Nat) (c : signature.Selection) (m : budget.Meter)
    (i : Usize), c.answers.val.length - i.val = k → c.plans.val.length = i.val → Good g c →
    c.answers.val.length ≤ c.system.equations.val.length → (∀ x ∈ c.plans.val, Planned g x) →
    (∀ x ∈ c.system.uses.val, Neat g x) →
    signature.seal.Selection.seal_loop c.finished c.system c.plans c.forms c.bundles c.gates c.cycles
      c.answers c.refusals c.ranges c.rounds c.classifications c.interrupted g s m i
      ⦃ d u => Sealed g c m d u ⦄ := by
  intro k
  induction k with
  | zero =>
    intro c m i rest size good few plans neat
    rw [signature.seal.Selection.seal_loop.eq_def]
    have out : c.answers.val[i.val]? = none := by rw [List.getElem?_eq_none_iff]; omega
    simp only [deref_val,fetch,out,bind_ok]
    step with seal_uses_runs good neat as ⟨d,frame,good',neat'⟩
    have same : d.plans = c.plans := by rw [frame]
    exact ⟨by rw [same]; exact frame,by rw [same],fun x h => .inl (same ▸ h),good',
      fun x h => plans x (same ▸ h),neat',.refl m⟩
  | succ k ih =>
    intro c m i rest size good few plans neat
    rw [signature.seal.Selection.seal_loop.eq_def]
    have less : i.val < c.answers.val.length := by omega
    have top := c.answers.property
    obtain ⟨o,read⟩ : ∃ o, c.answers.val[i.val]? = some o := ⟨_,List.getElem?_eq_getElem less⟩
    have next := follows i less c.answers.property
    simp only [deref_val,fetch,read,bind_ok]
    step with equation_fit good.system (by omega : i.val < c.system.equations.val.length)
      as ⟨e,at_i,owner,own,_⟩
    have mem := List.mem_of_getElem? at_i
    refine via (fun ps => ps.val < g.patterns.val.length ∧
      (ps = e.own ∨ ∃ a, some a ∈ c.answers.val ∧ ps = a.patterns)) ?_ ?_
    · split
      · exact returns rfl ⟨own,.inl rfl⟩
      · rename_i a
        have given := List.mem_of_getElem? read
        step with level_low w owner as ⟨v,_⟩
        step with refused_runs as ⟨no⟩
        split
        · exact returns rfl ⟨own,.inl rfl⟩
        · exact returns rfl ⟨(good.answers a given).2,.inr ⟨a,given,rfl⟩⟩
    rintro ps ⟨low,source⟩
    step with plan_runs good (by omega : i.val < c.system.equations.val.length) ps
      as ⟨p,mine,e',at_i',own',asked⟩
    cases Option.some.inj (at_i.symm.trans at_i')
    have drawn : Drawn c p := ⟨e,mem,own',by rw [mine]; exact source⟩
    have planned : Planned g p := ⟨by rw [own']; exact own,by rw [mine]; exact low,asked⟩
    simp only [lift,bind_ok]
    step with allocate_runs as ⟨b,m',later,_⟩
    split
    · obtain ⟨l,push,eq⟩ := RustM2.push c.plans p (by omega)
      rw [push,bind_ok]
      refine WP.spec_mono (ih {c with plans := l} m' _ (by rw [next]; dsimp only; omega)
        (by rw [next]; simp [eq,size]) ⟨good.system,good.answers,good.gates⟩ few ?_ neat) ?_
      · intro x h
        simp only [eq,List.mem_append,List.mem_singleton] at h
        rcases h with h | rfl
        · exact plans x h
        · exact planned
      · rintro ⟨d,u⟩ ⟨frame,older,drawn',good',plans',neat',later'⟩
        refine ⟨frame,?_,?_,good',plans',neat',later.trans later'⟩
        · refine List.IsPrefix.trans ?_ older
          simp [eq]
        · intro x h
          rcases drawn' x h with h | h
          · simp only [eq,List.mem_append,List.mem_singleton] at h
            rcases h with h | rfl
            · exact .inl h
            · exact .inr drawn
          · exact .inr h
    · exact returns rfl ⟨rfl,List.prefix_rfl,fun x h => .inl h,good,plans,neat,later⟩

/-- Sealing returns for every meter. -/
theorem source_sealed_plans (w : World g s f t R) (_lists : Lists g) (good : Good g c)
    (few : c.answers.val.length ≤ c.system.equations.val.length) (plans : ∀ x ∈ c.plans.val, Planned g x)
    (neat : ∀ x ∈ c.system.uses.val, Neat g x) (m : budget.Meter) :
    signature.seal.Selection.seal c g s m ⦃ d u => Sealed g c m d u ⦄ := by
  unfold signature.seal.Selection.seal
  dsimp only
  split
  · exact returns rfl ⟨rfl,List.prefix_rfl,fun x h => .inl h,good,plans,neat,.refl m⟩
  · exact seal_loop_runs w _ c m _ rfl (by simp) good few plans neat

end RustM4.Configured.SourceSealing
