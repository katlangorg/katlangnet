import Proofs.M4.Iteration
import Proofs.M4.Meter
import Proofs.M4.Route
import Proofs.M4.RegionGate

/-! The rewrite consults one choice table in recorded order. A unit with
a refusal keeps its original bodies. Every other body uses this table
for both its ordinary edits and its alias decision. -/

namespace RustM4.Applied

open Aeneas.Std katlang_kernel RustM2

structure State where
  program : graph.Graph
  map : overlay.Map
  meter : budget.Meter
  log : rewrite.Rewrites

abbrev Facts := katlang_kernel.structure.Facts

inductive Process (env : scope.Scopes) (facts : Facts) (s : signature.Selection) :
    State → List graph.Instance → State → Prop where
  | nil {a} : Process env facts s a [] a
  | skipped {a} {i : graph.Instance} {rest z} {level : scope.Level} :
    env.levels.val[i.val]? = some level → Lifting.blocked s level.region = true →
    Process env facts s a rest z → Process env facts s a (i::rest) z
  | cons {a} {i : graph.Instance} {rest z} {spent r g m b u} {level : scope.Level} :
    env.levels.val[i.val]? = some level → Lifting.blocked s level.region = false →
    budget.Meter.spend a.meter 1#usize = .ok (true,spent) →
    rewrite.Rewrites.body a.log a.program a.map env s i spent = .ok (r,g,m,b) →
    rewrite.alias g m facts s i = .ok u →
    Process env facts s ⟨u,m,b,r⟩ rest z → Process env facts s a (i::rest) z

variable {env : scope.Scopes} {facts : Facts} {s : signature.Selection} {a z : State}

def scan (env : scope.Scopes) (facts : Facts) (s : signature.Selection)
    (it : Iter graph.Instance) (a : State) :=
  rewrite.prepared_loop it a.program a.map env facts s.finished s.system.units s.system.equations s.system.earlier
    s.system.uses s.system.signatures s.system.conflicts s.system.order s.system.rows
    s.plans s.forms s.bundles s.gates s.cycles s.answers s.refusals s.ranges s.rounds s.classifications s.interrupted
    a.meter a.log

theorem failed {m : budget.Meter} {b : Bool} {t}
    (call : budget.Meter.spend m 1#usize = .ok (b,t)) :
    b = t.failure.isNone ∧ (m.failure ≠ none → t.failure = m.failure) := by
  simp only [budget.Meter.spend,lift,bind_ok] at call
  split at call
  · cases h : m.failure <;>
      simp [budget.Meter.stop,h,core.option.Option.is_none] at call <;>
      obtain ⟨rfl,rfl⟩ := call <;> simp [h]
  cases h : m.failure <;> cases v : m.cancel_at <;>
    simp [v,h,budget.Meter.stop,core.option.Option.is_none] at call
  all_goals try split at call
  all_goals try simp at call
  all_goals (obtain ⟨rfl,rfl⟩ := call; simp)

theorem walked {it ids} (tail : Rest it ids)
    (done : scan env facts s it a = .ok (z.program,z.map,z.meter,z.log))
    (ok : z.meter.failure = none) :
    a.meter.failure = none ∧ Process env facts s a ids z := by
  induction ids generalizing it a with
  | nil =>
    rw [scan,rewrite.prepared_loop,exhausted tail,bind_ok] at done
    cases a
    cases z
    cases Result.ok_injective done
    exact ⟨ok,.nil⟩
  | cons i ids ih =>
    obtain ⟨k,get,more⟩ := RustM2.more tail
    rw [scan,rewrite.prepared_loop,get,bind_ok] at done
    obtain ⟨level,read,done⟩ := returned done
    have whereAt : env.levels.val[i.val]? = some level := by
      simp only [scope.Scopes.level,fetch,bind_ok] at read
      cases h : env.levels.val[i.val]? <;> simp [h] at read
      exact congrArg some read
    rw [Lifting.refusal_range,bind_ok] at done
    by_cases decision : Lifting.blocked s level.region = true
    · simp only [decision,↓reduceIte] at done
      obtain ⟨ok,trace⟩ := ih more (a := a) done
      exact ⟨ok,.skipped whereAt decision trace⟩
    rw [ite_eq_right decision] at done
    obtain ⟨⟨b,t⟩,spent,done⟩ := returned done
    have proof := failed spent
    cases b
    · have same : t = z.meter := by
        have h := Result.ok_injective done
        exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1
      have := proof.1
      simp [same,ok] at this
    obtain ⟨⟨r,g,m,b⟩,body,done⟩ := returned done
    obtain ⟨u,changed,done⟩ := returned done
    have next : scan env facts s k ⟨u,m,b,r⟩ = .ok (z.program,z.map,z.meter,z.log) := by
      cases h : b.failure with
      | none =>
        simp only [core.option.Option.is_some,h] at done
        exact done
      | some e =>
        simp [core.option.Option.is_some,h] at done
        have same : b = z.meter := by simp_all
        rw [same,ok] at h
        cases h
    obtain ⟨_,checked⟩ := ih more (a := ⟨u,m,b,r⟩) next
    refine ⟨?_,.cons whereAt (by simpa using decision) spent body changed checked⟩
    by_contra error
    have eq := proof.2 error
    have denied := proof.1
    simp [eq,error] at denied

theorem start :
    ∃ r, rewrite.Rewrites.empty = .ok r ∧ r.complete = false ∧
      r.applications.val = [] ∧ r.bundles.val = [] := by
  obtain ⟨_,new,_,_,_⟩ := Ownership.empty rewrite.Source
  obtain ⟨_,ordinary,_,_,_⟩ := Ownership.empty rewrite.forward.Ordinary
  simp [rewrite.Rewrites.empty,new,ordinary,catalog.Table.new,catalog.Catalog.new]

theorem incomplete (stop : s.finished = false ∨ Lifting.blocked s 0#usize = true)
    (g : graph.Graph) (u : overlay.Map) (env : scope.Scopes) (facts : Facts) (m : budget.Meter) :
    ∃ r, rewrite.apply g u env facts s m = .ok (r,g,u,m) ∧ r.complete = false ∧
      r.applications.val = [] ∧ r.bundles.val = [] := by
  obtain ⟨r,init,empty⟩ := start
  refine ⟨r,?_,empty⟩
  rcases stop with h|h
  · simp [rewrite.apply,init,h]
  cases b : s.finished <;> simp [rewrite.apply,init,b,Lifting.refusal_range,h]

theorem all {out g g' u u' m m'}
    (done : rewrite.apply g u env facts s m = .ok (out,g',u',m'))
    (ready : out.complete = true) :
    m'.failure = none ∧ m.failure = none ∧ s.finished = true ∧ Lifting.blocked s 0#usize = false ∧
      ∃ r last, rewrite.Rewrites.empty = .ok r ∧
        Process env facts s ⟨g,u,m,r⟩ s.system.order.val ⟨g',u',m',last⟩ ∧
        out = {last with complete := true} := by
  obtain ⟨r,init,_,_⟩ := start
  have proceeds : s.finished = true ∧ Lifting.blocked s 0#usize = false := by
    by_contra h
    have stop : s.finished = false ∨ Lifting.blocked s 0#usize = true := by
      cases hf : s.finished <;> cases hb : Lifting.blocked s 0#usize <;> simp [hf,hb] at h ⊢
    obtain ⟨w,run,closed,_⟩ := incomplete stop g u env facts m
    cases Result.ok_injective (run.symm.trans done)
    cases closed.symm.trans ready
  simp only [rewrite.apply,rewrite.prepared,init,proceeds.1,Lifting.refusal_range,proceeds.2,
    Bool.false_eq_true,↓reduceIte,core.slice.Slice.iter,bind_ok] at done
  obtain ⟨⟨a,b,c,x⟩,visit,done⟩ := returned done
  cases Result.ok_injective done
  have ok : m'.failure = none := by
    cases h : m'.failure <;> simp [h] at ready ⊢
  have rest : Rest (α := graph.Instance) ⟨alloc.vec.Vec.deref s.system.order,0⟩
      s.system.order.val := by simp [Rest]
  rw [←proceeds.1] at visit
  obtain ⟨before,proof⟩ := walked (a := ⟨g,u,m,r⟩) (z := ⟨g',u',m',x⟩)
    (env := env) (facts := facts) (s := s) rest visit ok
  exact ⟨ok,before,proceeds.1,proceeds.2,r,x,init,proof,by simp [ok]⟩

end RustM4.Applied
