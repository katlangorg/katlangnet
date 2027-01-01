import Proofs.M4.SourceSealingRegisters
import Proofs.M4.SourceSealingRuns

/-! The state in which an operation starts. The table of the uses grows by empty uses, each new
equation belongs to a body of the order, and the new plans have the lists of the equations. -/

namespace RustM4.Configured.SourceSealing

open Aeneas Aeneas.Std Result katlang_kernel SourceChoosing Access.Root Runs

variable {g h : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {c c1 d : signature.Selection}
  {y : signature.System} {m u : budget.Meter}

private theorem uses_opened (g) : ∀ v, (∀ x ∈ v.val, Neat g x) →
    Returns (fun w => ∀ x ∈ w.1.val, Neat g x) (signature.System.reopen_loop0 v g) := by
  apply signature.System.reopen_loop0.fixpoint_induct g
    (motive := fun loop => ∀ v, (∀ x ∈ v.val, Neat g x) → Returns (fun w => ∀ x ∈ w.1.val, Neat g x) (loop v))
  · frame_admissible
  · intro loop ih v neat w run
    dsimp only at run
    split at run
    · obtain ⟨x,new,run⟩ := returned run
      unfold signature.Use.new at new
      cases Result.ok_injective new
      obtain ⟨v1,push,run⟩ := returned run
      refine ih v1 ?_ w run
      intro x hx
      rw [push_ran push] at hx
      rcases List.mem_append.mp hx with old | new
      · exact neat x old
      · rw [List.mem_singleton.mp new]
        exact ⟨nofun,nofun⟩
    · cases Result.ok_injective run
      exact neat

private theorem reopen_ran (run : signature.Selection.reopen c g = .ok c1)
    (neat : ∀ x ∈ c.system.uses.val, Neat g x) : c1.plans = c.plans ∧ c1.system.equations = c.system.equations ∧
      ∀ x ∈ c1.system.uses.val, Neat g x := by
  unfold signature.Selection.reopen signature.System.reopen at run
  obtain ⟨z,one,run⟩ := returned run
  obtain ⟨⟨v,_⟩,two,one⟩ := returned one
  obtain ⟨⟨_,_⟩,_,one⟩ := returned one
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective one
  cases Result.ok_injective run
  exact ⟨rfl,rfl,uses_opened _ _ neat _ two⟩

/-- Only the answers differ. -/
private def Answering (c d : signature.Selection) : Prop := d.system = c.system ∧ d.plans = c.plans

private instance : Chained Answering := ⟨fun a b => ⟨b.1.trans a.1,b.2.trans a.2⟩⟩

private theorem answers_ran : ∀ c, Tells Answering c (signature.Selection.prepare_loop0 c) := by
  apply signature.Selection.prepare_loop0.fixpoint_induct (motive := fun loop => ∀ c, Tells Answering c (loop c))
  · frame_admissible
  · intro loop ih c
    dsimp only
    split
    · apply over
      intro v
      exact moved (d := {c with answers := v}) ⟨rfl,rfl⟩ (ih _)
    · exact finished ⟨rfl,rfl⟩

/-- Each new plan has the lists of one equation and no demands. -/
private theorem plans_ran (v v1 i v2 v3 v4 v5 v6) : ∀ v7, Returns (fun w => ∀ x ∈ w.val, x ∈ v7.val ∨
    ∃ e ∈ v1.val, x.own = e.own ∧ x.parameters = e.own ∧ x.dependencies.val = [])
      (signature.Selection.prepare_loop1 v v1 i v2 v3 v4 v5 v6 v7) := by
  apply signature.Selection.prepare_loop1.fixpoint_induct v v1 i v2 v3 v4 v5 v6
    (motive := fun loop => ∀ v7, Returns (fun w => ∀ x ∈ w.val, x ∈ v7.val ∨
      ∃ e ∈ v1.val, x.own = e.own ∧ x.parameters = e.own ∧ x.dependencies.val = []) (loop v7))
  · frame_admissible
  · intro loop ih v7 w run
    dsimp only at run
    split at run
    · obtain ⟨e,ask,run⟩ := returned run
      obtain ⟨v8,push,run⟩ := returned run
      have mem : e ∈ v1.val := by
        simp only [signature.System.equation,fetch,RustM2.deref_val,bind_ok] at ask
        split at ask
        · simp at ask
        · cases Result.ok_injective ask
          exact List.mem_of_getElem? ‹_›
      intro x hx
      rcases ih v8 w run x hx with old | new
      · rw [push_ran push] at old
        rcases List.mem_append.mp old with old | new
        · exact .inl old
        · rw [List.mem_singleton.mp new]
          exact .inr ⟨e,mem,rfl,rfl,by simp⟩
      · exact .inr new
    · cases Result.ok_injective run
      exact fun x hx => .inl hx

private theorem prepare_ran (run : signature.Selection.prepare c = .ok d) : d.system = c.system ∧
    ∀ x ∈ d.plans.val, x ∈ c.plans.val ∨
      ∃ e ∈ c.system.equations.val, x.own = e.own ∧ x.parameters = e.own ∧ x.dependencies.val = [] := by
  unfold signature.Selection.prepare at run
  obtain ⟨⟨z,v₁,v₂,v₃,v₄,v₅,v₆,v₇,v₈,v₉,x₁,x₂,x₃,x₄,x₅,x₆,x₇,x₈,x₉,y⟩,one,run⟩ := returned run
  obtain ⟨w,two,run⟩ := returned run
  have same := answers_ran _ _ one
  cases Result.ok_injective run
  have system : _ = c.system := same.1
  have plans : _ = c.plans := same.2
  refine ⟨system,?_⟩
  rw [← system,← plans]
  exact plans_ran _ _ _ _ _ _ _ _ _ w two

/-- **The start of an operation.** The markers, the demands and the plans are stored, and each
equation is registered with its own body. -/
theorem source_begun_uses (first : signature.Selection.reopen c g = .ok c1)
    (next : signature.equations.System.analyze c1.system g s f m = .ok (y,h,u))
    (last : signature.Selection.prepare {c1 with system := y} = .ok d)
    (neat : ∀ x ∈ c.system.uses.val, Neat g x) (plans : ∀ x ∈ c.plans.val, Planned g x)
    (old : Registered g c.system) (once : d.system.order.val.Nodup)
    (fresh : ∀ i ∈ d.system.order.val, ∀ e ∈ c.system.equations.val, e.owner ≠ i) (good : Good h d) :
    (∀ x ∈ d.system.uses.val, Neat h x) ∧ (∀ x ∈ d.plans.val, Planned h x) ∧ Registered h d.system := by
  obtain ⟨plans1,equations1,neat1⟩ := reopen_ran first neat
  obtain ⟨system,made⟩ := prepare_ran last
  dsimp only at system made
  have grown : Enlarged g h := by
    rcases analyze_ran next with ⟨_,same⟩ | more
    · rw [same]; exact .refl g
    · exact more.grown
  have uses : y.uses = c1.system.uses := by
    rcases analyze_ran next with ⟨same,_⟩ | more
    · rw [same]
    · exact more.uses
  refine ⟨fun x hx => ?_,fun x hx => ?_,?_⟩
  · rw [system,uses] at hx
    exact grown.neat (neat1 x hx)
  · rcases made x hx with before | ⟨e,mem,own,parameters,empty⟩
    · exact grown.planned (plans x (by rw [← plans1]; exact before))
    · have low := (good.system.owners e (by rw [system]; exact mem)).2
      exact ⟨own ▸ low,parameters ▸ low,by rw [empty]; simp⟩
  · rw [system]
    rw [system] at once fresh
    have before : ∀ e ∈ c.system.equations.val, Owning h e := by
      intro e he
      obtain ⟨x,read,rest⟩ := old.own e he
      exact ⟨x,by rw [grown.bodies]; exact read,rest⟩
    rcases analyze_ran next with ⟨same,_⟩ | more
    · rw [same]
      refine ⟨?_,?_⟩
      · rw [equations1]; exact old.alone
      · rw [equations1]; exact before
    · obtain ⟨es,equations,owners,own⟩ := more.made
      rw [equations1] at equations
      refine ⟨?_,?_⟩
      · rw [equations,List.map_append]
        refine List.nodup_append.mpr ⟨old.alone,owners.nodup once,?_⟩
        intro i hi j hj same
        obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
        exact fresh j (owners.subset hj) e he same
      · intro e he
        rw [equations] at he
        rcases List.mem_append.mp he with he | he
        · exact before e he
        · obtain ⟨x,read,rest⟩ := own e he
          exact ⟨x,by rw [grown.bodies]; exact read,rest⟩

end RustM4.Configured.SourceSealing
